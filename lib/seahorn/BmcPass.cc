// SPDX-FileCopyrightText: 2026 The SeaHorn Authors
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#include "llvm/Analysis/LazyValueInfo.h"
#include "llvm/Analysis/PostDominators.h"
#include "llvm/Analysis/TargetLibraryInfo.h"
#include "llvm/Bitcode/BitcodeWriter.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Verifier.h"
#include "llvm/Pass.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/ToolOutputFile.h"
#include "llvm/Support/raw_ostream.h"

#include <algorithm>
#include <limits>

#include "seahorn/Analysis/CanFail.hh"
#include "seahorn/Analysis/ControlDependenceAnalysis.hh"
#include "seahorn/Analysis/GateAnalysis.hh"
#include "seahorn/Bmc.hh"
#include "seahorn/BvOpSem.hh"
#include "seahorn/BvOpSem2.hh"
#include "seahorn/CallUtils.hh"
#include "seahorn/CexExeGenerator.hh"
#include "seahorn/CexHarness.hh"
#include "seahorn/DfCoiAnalysis.hh"
#include "seahorn/PathBmc.hh"
#include "seahorn/SeaNewPmAnalyses.hh"
#include "seahorn/SeaNewPmPasses.hh"
#include "seahorn/SolverBmc.hh"
#include "seahorn/Support/SeaDebug.h"
#include "seahorn/Support/SeaLog.hh"
#include "seahorn/Support/Stats.hh"
#include "seahorn/Transforms/Utils/NameValues.hh"
#include "seahorn/config.h"

#include "seadsa/ShadowMem.hh"

namespace seahorn {
// defined in HornCex.cc
extern std::string HornCexFile;
} // namespace seahorn

// XXX temporary debugging aid
static llvm::cl::opt<bool> HornBv2("horn-bv2",
                                   llvm::cl::desc("Use bv2 semantics"),
                                   llvm::cl::init(false), llvm::cl::Hidden);

static llvm::cl::opt<bool> HornGSA("horn-gsa",
                                   llvm::cl::desc("Use Gated SSA for bmc"),
                                   llvm::cl::init(false), llvm::cl::Hidden);

static llvm::cl::opt<bool>
    ComputeCoi("horn-bmc-coi", llvm::cl::desc("Compute DataFlow-based COI"),
               llvm::cl::init(false), llvm::cl::Hidden);

static llvm::cl::opt<bool>
    BmcCexGen("horn-bmc-cexgen",
              llvm::cl::desc("Use new CexExeGenerator for bmc"),
              llvm::cl::init(false), llvm::cl::Hidden);

enum class BmcSolverKind { Z3, SMT_Z3, SMT_YICES2, SMT_BITWUZLA };

static llvm::cl::opt<BmcSolverKind> BmcSolver(
    "horn-bmc-solver",
    llvm::cl::desc("SMT Solver to use for Solver BMC engine"),
    llvm::cl::values(
        clEnumValN(BmcSolverKind::Z3, "z3", "Use Z3 directly"),
        clEnumValN(BmcSolverKind::SMT_Z3, "smt-z3", "Use Z3 interface"),
        clEnumValN(BmcSolverKind::SMT_YICES2, "smt-y2", "Use Yices2 interface"),
        clEnumValN(BmcSolverKind::SMT_BITWUZLA, "smt-bw",
                   "Use Bitwuzla interface")),
    llvm::cl::init(BmcSolverKind::Z3), llvm::cl::Hidden);

static llvm::cl::opt<unsigned> BmcSolverTimeout(
    "horn-bmc-solver-timeout",
    llvm::cl::desc("Time limit (sec) for each check of the Solver BMC engine "
                   "(--horn-bmc-solver=smt-*); a check that runs out answers "
                   "unknown. 0: no limit"),
    llvm::cl::init(0u), llvm::cl::Hidden);

namespace {
using namespace llvm;
using namespace seahorn;

class BmcPass : public llvm::ModulePass {
public:
  // Available BMC engines
  enum class BmcEngineKind { mono_bmc, path_bmc };

private:
  /// bmc engine type
  BmcEngineKind m_engine;
  /// output stream for encoded bmc problem
  raw_ostream *m_out;
  /// true if to run the solver, false if encode only
  bool m_solve;
  /// can-fail analysis
  CanFail *m_failure_analysis;

  GateAnalysis *m_gsa;

public:
  // analysis getters; wired from legacy getAnalysis (runOnModule) or from the
  // analysis managers (BmcPassNew)
  std::function<const CutPointGraph &(Function &)> m_cpgGetter;
  std::function<const llvm::TargetLibraryInfo &(Function &)> m_tliGetter;
  std::function<llvm::LazyValueInfo &(Function &)> m_lviGetter;
  std::function<GateAnalysis &(Function &)> m_gsaGetter;
  /// shadow-mem instrumentation for the new-PM route, where there is no pass
  /// object for Bv2OpSem to query; only the crab options need it
  seadsa::ShadowMem *m_shadowMem;

  static char ID;

  void setFailureAnalysis(CanFail *cf) { m_failure_analysis = cf; }

  BmcPass(BmcEngineKind engine = BmcEngineKind::mono_bmc,
          raw_ostream *out = nullptr, bool solve = true,
          seadsa::ShadowMem *shadowMem = nullptr)
      : llvm::ModulePass(ID), m_engine(engine), m_out(out), m_solve(solve),
        m_failure_analysis(nullptr), m_shadowMem(shadowMem) {}

  virtual bool runOnModule(Module &M) override {
    m_failure_analysis = getAnalysisIfAvailable<CanFail>();
    m_cpgGetter = [this](Function &F) -> const CutPointGraph & {
      return getAnalysis<CutPointGraph>(F);
    };
    m_tliGetter = [this](Function &F) -> const llvm::TargetLibraryInfo & {
      return getAnalysis<TargetLibraryInfoWrapperPass>().getTLI(F);
    };
    m_lviGetter = [this](Function &F) -> llvm::LazyValueInfo & {
      return getAnalysis<LazyValueInfoWrapperPass>(F).getLVI();
    };
    m_gsaGetter = [this](Function &F) -> GateAnalysis & {
      return getAnalysis<GateAnalysisPass>().getGateAnalysis(F);
    };
#ifdef HAVE_CLAM
    // -- processModule builds Bv2OpSem the same way on both routes (with no
    // -- pass object), so the crab options need the instrumentation here too
    m_shadowMem = &getAnalysis<seadsa::ShadowMemPass>().getShadowMem();
#endif
    return processModule(M);
  }

  /// shared by the legacy pass and BmcPassNew (getters already wired)
  bool processModule(Module &M) {
    LOG("bmc-pass", errs() << "Start BmcPass\n";);

    Function *main = M.getFunction("main");
    if (!main || main->isDeclaration()) {
      errs() << "WARNING: The program has no main() function.\n";
      errs() << "WARNING: Possibly all assertions have been "
             << "discharged by the front-end\n";
      errs() << "WARNING: Alternatively, use --entry ENTRY option to specify a"
             << "custom entry point\n";
      return false;
    }

    m_gsa = (HornGSA && m_gsaGetter) ? &m_gsaGetter(*main) : nullptr;

    return runOnFunction(*main);
  }

  void getAnalysisUsage(AnalysisUsage &AU) const override {
    AU.addRequired<TargetLibraryInfoWrapperPass>();
    AU.addRequired<seadsa::ShadowMemPass>();
    AU.addRequired<LazyValueInfoWrapperPass>();
    AU.addRequired<DominatorTreeWrapperPass>();

    AU.addRequired<CanFail>();
    AU.addRequired<NameValues>();
    AU.addRequired<TopologicalOrder>();
    AU.addRequired<CutPointGraph>();

    if (HornGSA)
      AU.addRequired<GateAnalysisPass>();

    AU.setPreservesAll();
  }

  bool runOnFunction(Function &F) {
    LOG("bmc-pass", errs() << "Starting BMC on " << F.getName() << "\n";);
    LOG("bmc.dumpf", errs() << F << "\n");
    if (m_failure_analysis) {
      bool canFail = false;
      if (!canFail) {
        // --- optimizer or ms can detect an error and make main
        //     unreachable. In that case, it will insert a call to
        //     seahorn.fail.
        Function *failureFn = F.getParent()->getFunction("seahorn.fail");
        for (auto &I : boost::make_iterator_range(inst_begin(F), inst_end(F))) {
          if (!isa<CallInst>(&I))
            continue;
          const auto *fn = getCalledFunction(cast<CallInst>(I));
          canFail |= (fn == failureFn);
        }
      }
      if (!canFail) {
        // --- we ask the can-fail analysis if the function can fail.
        canFail |= m_failure_analysis->canFail(&F);
      }

      if (!canFail) {
        errs() << "WARNING: no assertion was found ";
        errs() << "so either program does not have assertions or front-end "
                  "discharged them.\n";
        return false;
      }
    }

    const CutPointGraph &cpg = m_cpgGetter(F);
    const CutPoint &src = cpg.getCp(F.getEntryBlock());
    const CutPoint *dst = nullptr;

    // -- find return instruction. Assume it is unique
    for (auto &bb : F)
      if (llvm::isa<llvm::ReturnInst>(bb.getTerminator()) &&
          cpg.isCutPoint(bb)) {
        dst = &cpg.getCp(bb);
        break;
      }

    if (dst == nullptr) {
      ERR << "Function " << F.getName()
          << " does not have a unique return block"
             "This is not expected during BMC. Aborting.";
      return false;
    }

    if (!cpg.getEdge(src, *dst)) {
      ERR << "No direct entry-to-exit path in " << F.getName() << ". "
          << "Commonly caused by loops. Ensure the input to BMC is loop-free";

      LOG("cpg_bmc", cpg.print(llvm::errs(), F.getParent()));
      return false;
    }

    ExprFactory efac;

    if (m_engine == BmcEngineKind::mono_bmc) {
      std::unique_ptr<OperationalSemantics> sem;
      if (HornBv2) {
        auto bv2Sem =
            std::make_unique<Bv2OpSem>(efac, F.getParent()->getDataLayout(),
                                       m_failure_analysis, m_lviGetter, MEM);
#ifdef HAVE_CLAM
        // -- no pass object on this route, so hand the instrumentation over
        // -- explicitly; required by the --horn-bv2-crab-* options
        bv2Sem->setShadowMem(m_shadowMem);
#endif
        sem = std::move(bv2Sem);
      } else
        sem = std::make_unique<BvOpSem>(efac, F.getParent()->getDataLayout(),
                                        m_failure_analysis, MEM);

      if (ComputeCoi) {
        computeCoi(F, *sem);
      }
      if (BmcSolver == BmcSolverKind::Z3) {
        if (BmcSolverTimeout > 0)
          WARN << "--horn-bmc-solver-timeout is ignored by the direct z3 "
                  "engine; it applies to --horn-bmc-solver=smt-*";

        EZ3 zctx(efac);
        // XXX: uses OperationalSemantics but trace generation still depends on
        // LegacyOperationalSemantics
        BmcEngine bmc(*sem, zctx);

        bmc.addCutPoint(src);
        bmc.addCutPoint(*dst);
        LOG("bmc", errs() << "BMC from: " << src.bb().getName() << " to "
                          << dst->bb().getName() << "\n";);
        runBmcEngine(bmc, F);
      } else {

        // XXX: uses OperationalSemantics but trace generation still depends on
        // LegacyOperationalSemantics
        SolverKind solver_kind;
        switch (BmcSolver) {
        case BmcSolverKind::SMT_Z3:
          solver_kind = SolverKind::Z3;
          break;
        case BmcSolverKind::SMT_YICES2:
          solver_kind = SolverKind::YICES2;
          break;
        case BmcSolverKind::SMT_BITWUZLA:
          solver_kind = SolverKind::BITWUZLA;
          break;
        default:
          LOG("bmc", errs()
                         << "Unkown solver kind; use either Z3 or Yices2 \n";);
          Stats::stop("BMC");
          return false;
        }
        SolverBmcEngine bmc(*sem, solver_kind);
        if (BmcSolverTimeout > 0) {
          uint64_t ms = static_cast<uint64_t>(BmcSolverTimeout) * 1000;
          if (!bmc.setTimeout(static_cast<unsigned>(std::min<uint64_t>(
                  ms, std::numeric_limits<unsigned>::max()))))
            WARN << "this solver cannot limit its checks, so "
                    "--horn-bmc-solver-timeout is ignored";
        }

        bmc.addCutPoint(src);
        bmc.addCutPoint(*dst);
        LOG("bmc", errs() << "BMC from: " << src.bb().getName() << " to "
                          << dst->bb().getName() << "\n";);
        runSolverBmcEngine(bmc, F);
      }
    } else if (m_engine == BmcEngineKind::path_bmc) {
      if (BmcSolverTimeout > 0)
        WARN << "--horn-bmc-solver-timeout applies to mono BMC; path BMC "
                "uses --horn-bmc-path-timeout";

      auto const &dl = F.getParent()->getDataLayout();
      std::unique_ptr<OperationalSemantics> sem =
          std::make_unique<BvOpSem>(efac, *this, dl, MEM);

      // Use ShadowMem to translate memory instructions to Crab arrays
      // preserving memory SSA form.
      auto &sm = getAnalysis<seadsa::ShadowMemPass>().getShadowMem();

      // XXX: use of legacy operational semantics
      auto &tli = getAnalysis<TargetLibraryInfoWrapperPass>();
      PathBmcEngine bmc(*sem, tli, sm);

      bmc.addCutPoint(src);
      bmc.addCutPoint(*dst);
      LOG("bmc", errs() << "Path BMC from: " << src.bb().getName() << " to "
                        << dst->bb().getName() << "\n";);
      runPathBmcEngine(bmc, F);
    }
    return false;
  }

  StringRef getPassName() const override { return "BmcPass"; }

  void computeCoi(Function &F, OperationalSemantics &sem) {
    DfCoiAnalysis dfCoi;

    auto computeDependence = [&](Function *f) {
      if (f) {
        for (auto *u : f->users()) {
          if (auto *CI = dyn_cast<CallInst>(u)) {
            if (CI->getCaller() != &F)
              continue;
            dfCoi.analyze(*CI);
          }
        }
      }
    };

    Module *m = F.getParent();
    assert(m);
    // -- compute dependence of the following `intrinsics`
    computeDependence(m->getFunction("verifier.assume"));
    computeDependence(m->getFunction("verifier.assume.not"));
    computeDependence(m->getFunction("sea.assert.if"));
    computeDependence(m->getFunction("verifier.assert.not"));
    computeDependence(m->getFunction("verifier.assert"));
    // add opsem control commands to filter
    computeDependence(m->getFunction("sea.tracking_on"));
    computeDependence(m->getFunction("sea.tracking_off"));

    // install dependence filter in operational semantics
    auto &filter = dfCoi.getCoi();
    sem.addToFilter(filter.begin(), filter.end());
  }

  void runBmcEngine(BmcEngine &bmc, Function &F) {
    Stats::resume("BMC");
    bmc.encode();

    Stats::uset("bmc.dag_sz", dagSize(bmc.getFormula()));
    Stats::uset("bmc.circ_sz", boolop::circSize(bmc.getFormula()));

    LOG("bmc.simplify",
        // --
        Expr vc = mknary<AND>(bmc.getFormula());
        Expr vc_simpl = z3_simplify(bmc.zctx(), vc);
        llvm::errs() << "VC:\n"
                     << z3_to_smtlib(bmc.zctx(), vc) << "\n~~~~\n"
                     << "Simplified VC:\n"
                     << z3_to_smtlib(bmc.zctx(), vc_simpl) << "\n");

    if (m_out)
      bmc.toSmtLib(*m_out);

    if (!m_solve) {
      LOG("bmc", errs() << "Stopping before solving\n";);
      Stats::stop("BMC");
      return;
    }

    Stats::resume("BMC.solve");
    auto res = bmc.solve();
    Stats::stop("BMC.solve");

    Stats::stop("BMC");

    if (res)
      outs() << "sat";
    else if (!res)
      outs() << "unsat";
    else
      outs() << "unknown";
    outs() << "\n";

    if (res)
      Stats::sset("Result", "FALSE");
    else if (!res)
      Stats::sset("Result", "TRUE");

    LOG(
        "bmc_z3stats", z3::stats stats = bmc.getStats();
        llvm::SmallString<1024> msg;
        llvm::raw_svector_ostream out(msg); for (unsigned i = 0;
                                                 i < stats.size(); ++i) {
          out << "Z3_STAT " << stats.key(i) << ": ";
          if (stats.is_uint(i)) {
            out << stats.uint_value(i);
          } else if (stats.is_double(i)) {
            out << stats.double_value(i);
          } else {
            // Fallback for any unexpected type, though Z3 typically uses uint
            // and double.
            out << "Unknown value type";
          }
          out << "\n";
        } errs() << out.str(););
    LOG(
        "bmc_core",
        // producing bmc core is expensive. Enable only if specifically
        // requested
        if (!res) {
          ExprVector core;
          bmc.unsatCore(core);
          errs() << "CORE BEGIN\n";
          for (auto c : core)
            errs() << *c << "\n";
          errs() << "CORE END\n";
        });

    LOG("cex", {
      if (res) {
        errs() << "Analyzed Function:\n" << F << "\n";
        errs() << "Trace \n";
        ZBmcTraceTy trace(bmc.getTrace());
        trace.print(errs());
        // dump to harness file
        StringRef CexFileRef(HornCexFile);
        if (CexFileRef != "") {
          if (CexFileRef.ends_with(".ll") || CexFileRef.ends_with(".bc")) {
            auto const &tli = m_tliGetter(F);
            auto const &dl = F.getParent()->getDataLayout();
            if (BmcCexGen) {
              cexGen::CexExeGenerator<ZBmcTraceTy> cex(trace, dl, tli,
                                                       F.getContext());
              cex.saveCexModuleToFile(CexFileRef);
            } else {
              BmcTraceWrapper<ZBmcTraceTy> trace_wrapper(trace);
              dumpLLVMCex(trace_wrapper, CexFileRef, dl, tli, F.getContext());
            }
          } else {
            WARN << "The Bmc engine only generates harnesses in bitcode "
                    "format";
          }
        }
      }
    });
  }

  void runSolverBmcEngine(SolverBmcEngine &bmc, Function &F) {

    Stats::resume("BMC");
    bmc.encode();

    Stats::uset("bmc.dag_sz", dagSize(bmc.getFormula()));
    Stats::uset("bmc.circ_sz", boolop::circSize(bmc.getFormula()));

    if (m_out)
      bmc.toSmtLib(*m_out);

    if (!m_solve) {
      LOG("bmc", errs() << "Stopping before solving\n";);
      Stats::stop("BMC");
      return;
    }

    Stats::resume("BMC.solve");
    auto res = bmc.solve();
    Stats::stop("BMC.solve");

    Stats::stop("BMC");

    if (res == SolverResult::SAT)
      outs() << "sat";
    else if (res == SolverResult::UNSAT)
      outs() << "unsat";
    else
      outs() << "unknown";
    outs() << "\n";

    if (res == SolverResult::SAT)
      Stats::sset("Result", "FALSE");
    else if (res == SolverResult::UNSAT)
      Stats::sset("Result", "TRUE");

    LOG("cex", {
      if (res == SolverResult::SAT) {
        errs() << "Analyzed Function:\n" << F << "\n";
        errs() << "Trace \n";
        SolverBmcTraceTy trace(bmc.getTrace());
        trace.print(errs());
        StringRef CexFileRef(HornCexFile);
        if (CexFileRef != "") {
          if (CexFileRef.ends_with(".ll") || CexFileRef.ends_with(".bc")) {
            auto const &tli = m_tliGetter(F);
            auto const &dl = F.getParent()->getDataLayout();
            if (BmcCexGen) {
              cexGen::CexExeGenerator<SolverBmcTraceTy> cex(trace, dl, tli,
                                                            F.getContext());
              cex.saveCexModuleToFile(CexFileRef);
            } else {
              BmcTraceWrapper<SolverBmcTraceTy> trace_wrapper(trace);
              dumpLLVMCex(trace_wrapper, CexFileRef, dl, tli, F.getContext());
            }
          } else {
            WARN << "The Bmc engine only generates harnesses in bitcode "
                    "format";
          }
        }
      }
    });
  }

  void runPathBmcEngine(PathBmcEngine &bmc, Function &F) {
    Stats::resume("BMC");

    if (!m_solve) {
      LOG("bmc", errs() << "Stopping before solving\n";);
      Stats::stop("BMC");
      return;
    }

    auto res = bmc.solve();
    Stats::stop("BMC");

    if (res == SolverResult::SAT)
      outs() << "sat";
    else if (res == SolverResult::UNSAT)
      outs() << "unsat";
    else
      outs() << "unknown";
    outs() << "\n";

    if (res == SolverResult::SAT)
      Stats::sset("Result", "FALSE");
    else if (res == SolverResult::UNSAT)
      Stats::sset("Result", "TRUE");

    LOG(
        "cex", if (res == SolverResult::SAT) {
          errs() << "Analyzed Function:\n" << F << "\n";
          PathBmcTrace trace(bmc.getTrace());
          errs() << "Trace \n";
          trace.print(errs());
        });

    // TODO: generate a harness from PathBmcTrace
  }
};

char BmcPass::ID = 0;
} // namespace
namespace seahorn {
llvm::PreservedAnalyses BmcPassNew::run(llvm::Module &M,
                                        llvm::ModuleAnalysisManager &MAM) {
  auto &FAM =
      MAM.getResult<llvm::FunctionAnalysisManagerModuleProxy>(M).getManager();
  // -- the sink was filled when ShadowMemNewPmPass ran earlier in the pipeline
  seadsa::ShadowMem *shadowMem =
      m_shadowMemSink ? m_shadowMemSink->get() : nullptr;
  BmcPass P(BmcPass::BmcEngineKind::mono_bmc, m_out, m_solve, shadowMem);
  P.setFailureAnalysis(MAM.getResult<CanFailAnalysis>(M).get());
  P.m_cpgGetter = [&FAM](Function &F) -> const CutPointGraph & {
    return *FAM.getResult<CutPointGraphAnalysis>(F);
  };
  P.m_tliGetter = [&FAM](Function &F) -> const llvm::TargetLibraryInfo & {
    return FAM.getResult<llvm::TargetLibraryAnalysis>(F);
  };
  P.m_lviGetter = [&FAM](Function &F) -> llvm::LazyValueInfo & {
    return FAM.getResult<llvm::LazyValueAnalysis>(F);
  };
  P.m_gsaGetter = [&MAM, &M](Function &F) -> GateAnalysis & {
    return MAM.getResult<GateAnalysisWrapper>(M)->getGateAnalysis(F);
  };
  P.processModule(M);
  return llvm::PreservedAnalyses::all();
}

Pass *createBmcPass(raw_ostream *out, bool solve) {
  return new BmcPass(BmcPass::BmcEngineKind::mono_bmc, out, solve);
}
Pass *createPathBmcPass(raw_ostream *out, bool solve) {
  return new BmcPass(BmcPass::BmcEngineKind::path_bmc, out, solve);
}

} // namespace seahorn

static llvm::RegisterPass<BmcPass> X("bmc-pass", "Run BMC engine");
