// SPDX-FileCopyrightText: 2026 The SeaHorn Authors
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#pragma once
/* Generic API for a solver */

#include "seahorn/Expr/ExprLlvm.hh"
#include "seahorn/Expr/Smt/Model.hh"
#include "llvm/ADT/iterator_range.h"

#include <memory>

namespace llvm {
class raw_ostream;
}

namespace seahorn {
namespace solver {

/** Kind of solver **/
enum class SolverKind { Z3, YICES2, BITWUZLA };

/** Result of the check */
enum class SolverResult {
  /** Formula is satisfiable */
  SAT,
  /** Formula is unsatisfiable */
  UNSAT,
  /** The result is unknown */
  UNKNOWN,
  /** There was an error    */
  ERROR,
};

class Solver {
public:
  
  using model_ref = std::shared_ptr<Model>;
  using expr_const_it_range = llvm::iterator_range<expr::ExprVector::const_iterator>;
  
  Solver() {}
  
  virtual ~Solver() {}

  /* Tell the underlying solver without rtti */
  virtual SolverKind get_kind() const = 0;
  
  /* assert a formula */
  virtual bool add(expr::Expr exp) = 0;
  
  /** Check for satisfiability */
  virtual SolverResult check() = 0;

  /** Check for satisfiability */
  virtual SolverResult check_with_assumptions(const expr_const_it_range& lits) = 0;

  /** Return an unsatisfiable core */
  virtual void unsat_core(expr::ExprVector& out) = 0;
  
  /** Push a context */
  virtual void push() = 0;
  
  /** Pop a context */
  virtual void pop() = 0;

  /** Get a model */
  virtual model_ref get_model() = 0;

  /** Clear all assertions */
  virtual void reset() = 0;

  /** Write asserted formulas to SMT-LIB format **/
  virtual void to_smt_lib(llvm::raw_ostream& o) = 0;

  /** Limit each later check to \p ms milliseconds of wall-clock time (0:
      no limit), as closely as the solver can stop. A check that runs out
      answers UNKNOWN. Returns false if this solver cannot limit its checks
      (then nothing changes). **/
  virtual bool set_timeout(unsigned ms) { return false; }
};
}
}
