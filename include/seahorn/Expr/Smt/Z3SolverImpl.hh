// SPDX-FileCopyrightText: 2026 The SeaHorn Authors
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#pragma once

#include "seahorn/Expr/Smt/Solver.hh"
#include "seahorn/Expr/Smt/EZ3.hh"
#include "seahorn/Expr/Smt/Z3ModelImpl.hh"
#include "llvm/Support/raw_ostream.h"

#include <algorithm>

namespace seahorn {
namespace solver {

class z3_solver_impl : public Solver {
  expr::ExprFactory& m_efac;
  std::unique_ptr<EZ3> m_zctx;
  std::unique_ptr<ZSolver<EZ3>> m_solver;
  SolverResult m_last_result;
  // -- set_timeout's limit in ms; 0: none
  unsigned m_timeout_ms = 0;

  void apply_timeout() {
    ZParams<EZ3> params(*m_zctx);
    // -- the largest value is no limit (as in PathBmcUtil.cc), so a limit
    // -- stops one short of it
    params.set(":timeout", m_timeout_ms != 0
                               ? std::min(m_timeout_ms, 4294967294u)
                               : 4294967295u);
    m_solver->set(params);
  }

public:

  using model_ref = typename Solver::model_ref;
  
  z3_solver_impl(expr::ExprFactory &efac)
    : Solver()
    , m_efac(efac)
    , m_zctx(new EZ3(m_efac))
    , m_solver(new ZSolver<EZ3>(*m_zctx))
    , m_last_result(SolverResult::UNKNOWN) {}

  ~z3_solver_impl() = default;
  
  SolverKind get_kind() const override { return SolverKind::Z3;}

  EZ3& get_context() { return *m_zctx;}
  
  ZSolver<EZ3>& get_solver() { return *m_solver;}
  
  virtual bool add(expr::Expr exp) override {
    m_solver->assertExpr(exp);
    return true;
  }
  
  /** Check for satisfiability */
  virtual SolverResult check() override {
    auto res = m_solver->solve();
    if (res) {
      m_last_result = SolverResult::SAT;
    } else if (!res) {
      m_last_result = SolverResult::UNSAT;
    } else {
      m_last_result = SolverResult::UNKNOWN; 
    }
    return m_last_result;
  }

  
  virtual SolverResult check_with_assumptions(const expr_const_it_range& lits) override {
    auto res = m_solver->solveAssuming(lits);
    if (res) {
      m_last_result = SolverResult::SAT;
    } else if (!res) {
      m_last_result = SolverResult::UNSAT;
    } else {
      m_last_result = SolverResult::UNKNOWN; 
    }
    return m_last_result;
  }

  virtual void unsat_core(expr::ExprVector& out) override {
    m_solver->unsatCore(std::back_inserter(out));
  }
  
  /** Push a context */
  virtual void push() override {
    m_solver->push();
  }
  
  /** Pop a context */
  virtual void pop() override {
    m_solver->pop();
  }

  /** Clear all assertions */
  virtual void reset() override {
    m_solver->reset();
    // -- the limit stays (the Bitwuzla adapter keeps it too)
    if (m_timeout_ms != 0)
      apply_timeout();
  }

  /** Limit each later check, with Z3's timeout parameter */
  virtual bool set_timeout(unsigned ms) override {
    m_timeout_ms = ms;
    apply_timeout();
    return true;
  }

  /** Get a model */
  virtual model_ref get_model() override {
    assert(m_last_result == SolverResult::SAT);
    ZModel<EZ3> model = m_solver->getModel();
    return model_ref(new z3_model_impl(model));
  }

  /** Write asserted formulas to SMT-LIB format **/
  virtual void to_smt_lib(llvm::raw_ostream& o) override {
    m_solver->toSmtLib(o);

  }
};
}
}
