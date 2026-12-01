// SPDX-FileCopyrightText: 2026 The SeaHorn Authors
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#define DOCTEST_CONFIG_IMPLEMENT_WITH_MAIN

// Define the entry point for unit tests.
#include "seahorn/Expr/Smt/EZ3.hh"
#include "seahorn/Expr/ExprOpBinder.hh"
#include "seahorn/Expr/Expr.hh"
#include "seahorn/Expr/ExprOpBv.hh"
#include "seahorn/Expr/ExprGmp.hh"

#include "sea_doctest.hh" // doctest is last to avoid name clash

using namespace seahorn;
static Expr mkInt(unsigned num, ExprFactory &efac) {
  return mkTerm<expr::mpz_class>(num, efac);
}
static Expr mkIntConst(const std::string name, ExprFactory &efac) {
  return bind::intConst(mkTerm(name, efac));
}

static Expr mkBvConst(const std::string name, ExprFactory &efac,
                      unsigned width) {
  return bv::bvConst(mkTerm(name, efac), width);
}
TEST_CASE("expr.simplifier") {
  ExprFactory efac;
  EZ3 z3(efac);
  ZSimplifier<EZ3> zsimp(z3);
  zsimp.params().set("pull_cheap_ite", true);
  zsimp.params().set("ite_extra_rules", true);

  Expr k = mkIntConst("k", efac);
  Expr v1 = mkIntConst("v1", efac);
  Expr v2 = mkIntConst("v2", efac);
  Expr p = mkIntConst("p", efac);
  Expr oneE = mkInt(1, efac);
  Expr toSimp = mk<ITE>(
      mk<EQ>(oneE, mk<ITE>(mk<EQ>(k, p), oneE, mkInt(0, efac))), v1, v2);
  Expr expected = mk<ITE>(mk<EQ>(k, p), v1, v2);
  errs() << "before simp: " << *toSimp << "\n";
  Expr result = zsimp.simplify(toSimp);
  errs() << "simplified: " << *result << "\n";
  CHECK(expected == result);
}

TEST_CASE("expr.neg") {
  ExprFactory efac;
  EZ3 z3(efac);
  ZSimplifier<EZ3> zsimp(z3);


  unsigned w = 1;
  Expr x = mkBvConst("x", efac, 64);
  Expr one = bv::bvnum(1, 64, efac);

  // multiplication by -1 requires cast to signed
  Expr mone = bv::bvnum(-static_cast<signed>(w), 64, efac);
  // Expr mone =  bv::bvnum(mpz_class(w).neg(), 64, efac);
  Expr y = mk<BADD>(x, mone);
  Expr z = mk<BULE>(one, y);

  Expr res = mk<OR>(mk<EQ>(x, bv::bvnum(0, 64, efac)),
                    mk<BULE>(bv::bvnum(2, 64, efac), x));
  errs() << "before simp: " << *z << "\n";
  Expr sres = zsimp.simplify(z);
  errs() << "after simp: " << *sres << "\n";
  CHECK(res == sres);
}

// n-ary bvmul/bvxor: z3 simplify flattens (x*y)*w into one n-ary application.
// Marshalling it back to z3 must keep every operand.
template <typename Op> static void checkNaryRoundTrip() {
  ExprFactory efac;
  EZ3 z3(efac);
  ZSimplifier<EZ3> zsimp(z3);
  Expr x = mkBvConst("x", efac, 8);
  Expr y = mkBvConst("y", efac, 8);
  Expr w = mkBvConst("w", efac, 8);
  Expr v = mkBvConst("v", efac, 8);

  // round trip through z3 simplify
  Expr in = mk<EQ>(mk<Op>(mk<Op>(x, y), w), v);
  Expr out = zsimp.simplify(in);
  errs() << "in: " << *in << "\nout: " << *out << "\n";
  ZSolver<EZ3> s1(z3);
  s1.assertExpr(mk<NEG>(mk<EQ>(in, out)));
  CHECK(!s1.solve());

  // an arity-3 node marshalled directly equals the left fold
  Expr nary = mk<EQ>(mk<Op>(x, y, w), v);
  Expr fold = mk<EQ>(mk<Op>(mk<Op>(x, y), w), v);
  ZSolver<EZ3> s2(z3);
  s2.assertExpr(mk<NEG>(mk<EQ>(nary, fold)));
  CHECK(!s2.solve());

  // arity 4
  Expr nary4 = mk<EQ>(mknary<Op>(ExprVector{x, y, w, v}), x);
  Expr fold4 = mk<EQ>(mk<Op>(mk<Op>(mk<Op>(x, y), w), v), x);
  ZSolver<EZ3> s3(z3);
  s3.assertExpr(mk<NEG>(mk<EQ>(nary4, fold4)));
  CHECK(!s3.solve());
}

TEST_CASE("expr.nary_bvmul_roundtrip") { checkNaryRoundTrip<BMUL>(); }
TEST_CASE("expr.nary_bvxor_roundtrip") { checkNaryRoundTrip<BXOR>(); }
