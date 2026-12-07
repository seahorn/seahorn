// SPDX-FileCopyrightText: 2026 The SeaHorn Authors
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#ifdef WITH_BITWUZLA
#pragma once

#include "bitwuzla/cpp/bitwuzla.h"
#include "seahorn/Expr/Smt/MarshalBitwuzla.hh"
#include "seahorn/Expr/Smt/Solver.hh"

#include <chrono>
#include <cstdint>
#include <memory>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

namespace llvm {
class raw_ostream;
}

namespace seahorn {
namespace solver {

/// \brief The Solver interface on top of Bitwuzla
///
/// An assertion that cannot be encoded makes add() return false. Since
/// callers may ignore that (SolverBmc does), the solver also remembers it:
/// every check answers UNKNOWN until the pop() or reset() that removes it.
///
/// push() and pop() open and close scopes. pop() restores everything the
/// scope changed: its assertions, a failed add(), the model guards below.
/// A pop() with no scope open is an error: the caller's idea of the
/// assertions is lost, so every check answers UNKNOWN until reset(). So
/// after a check that throws (it answers ERROR): Bitwuzla may then be in
/// any state. In both cases to_smt_lib() prints only the reason.
///
/// check_with_assumptions() checks under assumptions, which must be Bool.
/// One that cannot be encoded, or is not Bool, makes that check UNKNOWN.
/// After an UNSAT check, unsat_core() gives the original assumption Exprs
/// that Bitwuzla found unsat with the assertions (empty after a plain
/// check()); at any other time it logs an error and gives nothing.
///
/// to_smt_lib() prints the assertions as they were added (see
/// BitwuzlaSmtLib.hh), never Bitwuzla's preprocessed formula. With an
/// assertion it could not encode, it prints only a comment saying so.
///
/// get_model() returns a bitwuzla_model_impl, which asks this solver for
/// values and is valid only until the next add(), check(),
/// check_with_assumptions(), push(), pop() or reset(); to_smt_lib() does
/// not end it. See BitwuzlaModelImpl.hh. While an assertion, or an
/// assumption of the last check, has an equality between arrays with
/// indices narrower than 32 bits, or a quantifier, models have no values.
///
/// Bitwuzla reports errors with exceptions. Every method catches them, so
/// none escapes into SeaHorn, which may be compiled without them.
///
/// set_timeout() limits each check; a check that runs out answers UNKNOWN.
/// Bitwuzla 0.9.1 looks at a deadline between preprocessing rounds, at the
/// start of bit-vector solving and in the SAT solver, so a quantifier-free
/// check stops at the next of those (one long preprocessing pass or
/// bit-blasting step can overrun the limit). Its quantifier procedure never
/// looks, so a check with a quantifier (asserted or assumed) first runs in
/// a child process, killed at the deadline; if the child answers sat or
/// unsat, the same deterministic check runs here, which then has the model
/// and the core: about twice the time it took.
///
/// Bitwuzla's own options come from --horn-bw-opt (NAME=VALUE; each is
/// checked by setBitwuzlaOption() when the command line is parsed). They
/// apply to every instance this solver builds: the first, and those after
/// reset() and the first check with assumptions. Local search alone
/// (bv-solver=prop) gets, for each of prop-nprops and prop-nupdates not set,
/// the value preprop's local search gets (10000 and 2000000), so a check it
/// cannot decide is unknown instead of never ending. A time limit does not
/// lift this budget; to search until the time limit, set both to 0.
/// --log=bw.opts prints the options each solver gives its instances (those set,
/// and those not at their default), before Bitwuzla derives others from them.
class bitwuzla_solver_impl : public Solver {
public:
  using model_ref = typename Solver::model_ref;

  /// \p time_limit_ms, if not 0, limits each check, as set_timeout() does.
  /// Bitwuzla's options are those given with --horn-bw-opt.
  explicit bitwuzla_solver_impl(uint64_t time_limit_ms = 0);
  /// The same with \p settings (each NAME=VALUE, as for --horn-bw-opt)
  /// instead of --horn-bw-opt. Throws std::invalid_argument for a setting
  /// that setBitwuzlaOption() refuses, so it is for callers built with
  /// exceptions (the unit tests).
  explicit bitwuzla_solver_impl(const std::vector<std::string> &settings,
                                uint64_t time_limit_ms = 0);
  ~bitwuzla_solver_impl() override;

  SolverKind get_kind() const override { return SolverKind::BITWUZLA; }

  bool add(expr::Expr exp) override;

  /** Check for satisfiability */
  SolverResult check() override;

  /** Check for satisfiability under the Bool assumptions \p lits */
  SolverResult check_with_assumptions(const expr_const_it_range &lits) override;

  /// The assumptions of the last check that Bitwuzla found unsat with the
  /// assertions, appended to \p out as the Exprs given, each once, in their
  /// order. Needs the last check to be UNSAT, with no change since.
  void unsat_core(expr::ExprVector &out) override;

  void push() override;
  void pop() override;

  /** Clear all assertions and scopes */
  void reset() override;

  /// A model of the last check. If that check was not sat, or the solver
  /// changed since, logs an error and returns a model without values.
  model_ref get_model() override;

  /** Write the assertions in SMT-LIB format */
  void to_smt_lib(llvm::raw_ostream &o) override;
  /// Limits each later check to \p ms milliseconds of wall-clock time (0:
  /// none), also after reset(); see above. Models and cores stay valid.
  bool set_timeout(unsigned ms) override;

private:
  /// Stops a check at its deadline: Bitwuzla asks terminate() while it
  /// solves (but not in its quantifier procedure)
  struct Deadline : public bitwuzla::Terminator {
    bool armed = false;
    std::chrono::steady_clock::time_point at;
    bool terminate() override;
    /// Sets the deadline \p ms milliseconds from now; 0: none
    void start(unsigned ms);
    void stop() { armed = false; }
  };
  /// Sets PRODUCE_MODELS and then \p settings on m_options. Returns why a
  /// setting is refused (and stops there), or ""
  std::string applySettings(const std::vector<std::string> &settings);
  /// The rest of construction, after applySettings(): the first instance
  /// and the time limit
  void start(uint64_t time_limit_ms);
  /// A new Bitwuzla instance with m_options and the deadline
  std::unique_ptr<bitwuzla::Bitwuzla> newInstance();
  /// Runs the check under \p assumptions in a child process, killed at the
  /// deadline. True if it answered sat or unsat in time (the caller runs it
  /// again here), or if no child could be started (then the check runs with
  /// the terminator only, and a warning); false if it ran out, died, or
  /// answered unknown
  bool finishesInTime(const std::vector<bitwuzla::Term> &assumptions);
  friend class bitwuzla_model_impl;
  /// The value of \p e in the model of generation \p generation, or nondet
  expr::Expr eval_in_model(expr::Expr e, uint64_t generation);
  /// Prints the model of generation \p generation; see bitwuzla_model_impl
  void print_model(llvm::raw_ostream &o, uint64_t generation);
  /// Checks under \p assumptions (empty for check()), after the caller set
  /// m_assumptions and their guards
  SolverResult solve(const std::vector<bitwuzla::Term> &assumptions);
  /// Sets the model guards for \p t, which is asserted (or assumed, if
  /// \p assumed)
  void guard(const bitwuzla::Term &t, bool assumed);
  /// Ends the life of models and cores
  void changed() { ++m_generation; }
  /// The scope of each assertion of m_terms
  std::vector<size_t> levels() const;
  /// Turns on PRODUCE_UNSAT_ASSUMPTIONS until the next reset(): a new
  /// Bitwuzla instance with the assertions in their scopes (see
  /// BitwuzlaSolverImpl.cc)
  void enableCores();
  /// PRODUCE_UNSAT_ASSUMPTIONS is on
  bool m_cores = false;

  bitwuzla::Options m_options;
  /// the options set by --horn-bw-opt (or the settings), by option
  std::vector<bool> m_set;
  /// local search with no step limit: an unsat check ends only at the time
  /// limit; warned about once, at the first check without one
  bool m_unbounded_search = false;
  bool m_warned_unbounded = false;
  // -- declared before everything that holds terms, so destroyed last
  bitwuzla::TermManager m_tm;
  marshal_bitwuzla m_marshal;
  /// set_timeout()'s limit in ms; 0: none
  unsigned m_timeout_ms = 0;
  // -- every instance holds a pointer to it, so it is declared before them
  Deadline m_deadline;
  std::unique_ptr<bitwuzla::Bitwuzla> m_bzla;

  /// why an assertion could not be encoded; empty if every one was. A pop()
  /// restores it.
  std::string m_unsupported;
  /// why the scopes are lost (a pop() with none open, or Bitwuzla failing
  /// to push or pop), or why the instance cannot be trusted (a check that
  /// threw); empty if neither. Only reset() clears it.
  std::string m_lost;

  /// the assertions since the last reset, for printing a model, and their
  /// terms, for to_smt_lib
  expr::ExprVector m_assertions;
  std::vector<bitwuzla::Term> m_terms;

  /// An assertion since the last reset has an equality between arrays whose
  /// index is narrower than 32 bits. Bitwuzla may then give constants wrong
  /// values (see BitwuzlaSolverImpl.cc), so models give none.
  bool m_narrow_array_eq = false;
  /// terms known to have no such equality inside
  std::unordered_set<bitwuzla::Term> m_no_array_eq;

  /// An assertion since the last reset has a forall or an exists (perhaps
  /// from an equality with a function). Reading a value may then make
  /// Bitwuzla solve again (see BitwuzlaSolverImpl.cc), so models give none.
  bool m_quantified = false;
  /// terms known to have no quantifier inside
  std::unordered_set<bitwuzla::Term> m_no_quantifier;

  /// What pop() restores, saved by push()
  struct Scope {
    size_t num_assertions;
    std::string unsupported;
    bool narrow_array_eq;
    bool quantified;
  };
  std::vector<Scope> m_scopes;

  /// the assumptions of the last check, each once, in the order given, with
  /// their terms; empty after check()
  std::vector<std::pair<bitwuzla::Term, expr::Expr>> m_assumptions;
  /// an assumption of the last check has what the two guards above look for
  bool m_assumed_narrow_array_eq = false;
  bool m_assumed_quantified = false;

  /// Increased by add(), check(), check_with_assumptions(), push(), pop()
  /// and reset(), each of which ends the life of a model and a core. It starts
  /// at 1, so the generation 0 is never current.
  uint64_t m_generation = 1;
  /// the generation of the last check that answered sat, 0 if none
  uint64_t m_sat_generation = 0;
  /// the generation of the last check that answered unsat, 0 if none
  uint64_t m_unsat_generation = 0;
  /// models hold a weak_ptr to this, so they know when the solver is gone
  std::shared_ptr<bitwuzla_solver_impl *> m_self;
};

/// Sets one of Bitwuzla's options on \p options from \p setting, which is
/// NAME=VALUE with the option's long name, as --horn-bw-opt gives it.
/// Returns why the setting is refused (it names the setting), or "" once it
/// is set. Refused:
/// - a NAME that is not a long option name;
/// - the options the adapter sets itself (models, unsat assumptions and
///   cores, the time limit), those for interpolants, and those that write
///   files;
/// - a SAT solver other than cadical (the others take no terminator, so
///   no time limit), and a memory limit above 2^44 - 1 MB (Bitwuzla's
///   conversion to bytes would wrap around);
/// - a VALUE that is not, for a Boolean option, 0, 1, true or false (in any
///   case); for a numeric one, a decimal number in the option's range; for
///   one with modes, one of its modes, compiled into this Bitwuzla.
std::string setBitwuzlaOption(bitwuzla::Options &options,
                              const std::string &setting);
} // namespace solver
} // namespace seahorn
#endif
