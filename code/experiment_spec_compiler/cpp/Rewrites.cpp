// Stage 3 proven algebraic rewrites pass `--vdist-rewrites` for the `vdist` dialect.
//
// Implements ONLY Isabelle-proved `strict_op`-sound rules that preserve value-local failure:
//   1. Identity steps: `x + 0 -> x`, `0 + x -> x`, `x - 0 -> x` (scalar and elementwise zero vector).
//   2. Constant-step combining: `(x +- c1) +- c2 -> x +- (c1 +- c2)` and `c2 + (x +- c1)`
//      using exact reduced rationals (`__int128` GCD reduction with `int64_t` overflow checks).
//
// Explicitly forbidden (never implemented here): `0 * x -> 0`, `x * 0 -> 0`, `x - x -> 0`,
// and any folding or removal of `vdist.instance`.

#include "ValueDist.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/PatternMatch.h"
#include "mlir/Pass/Pass.h"
#include "mlir/Transforms/GreedyPatternRewriteDriver.h"
#include <cstdint>
#include <numeric>
#include <optional>

using namespace mlir;
using namespace spec_compiler::vdist;

namespace {

std::optional<RatAttr> getConstRat(Value v) {
  if (auto c = v.getDefiningOp<ConstOp>())
    return c.getValue();
  return std::nullopt;
}

bool isZeroConst(Value v) {
  auto r = getConstRat(v);
  return r && r->getNum() == 0;
}

bool isZeroVec(Value v) {
  auto vec = v.getDefiningOp<VecOp>();
  if (!vec || vec.getElements().empty())
    return false;
  return llvm::all_of(vec.getElements(), isZeroConst);
}

bool isZeroConstOrVec(Value v) { return isZeroConst(v) || isZeroVec(v); }

bool matchLinearOffset(Value v, Value &base, RatAttr &offset, int &sign) {
  if (auto add = v.getDefiningOp<AddOp>()) {
    if (!isScalarType(add.getType()))
      return false;
    if (auto c = getConstRat(add.getRhs())) {
      base = add.getLhs();
      offset = *c;
      sign = 1;
      return true;
    }
    if (auto c = getConstRat(add.getLhs())) {
      base = add.getRhs();
      offset = *c;
      sign = 1;
      return true;
    }
    return false;
  }
  if (auto sub = v.getDefiningOp<SubOp>()) {
    if (!isScalarType(sub.getType()))
      return false;
    if (auto c = getConstRat(sub.getRhs())) {
      base = sub.getLhs();
      offset = *c;
      sign = -1;
      return true;
    }
  }
  return false;
}

LogicalResult rewriteLinearCombine(Operation *op, Type resultType, Value innerVal, int sign2, RatAttr c2,
                                   PatternRewriter &rewriter) {
  if (c2.getNum() == 0)
    return failure();
  Value x;
  RatAttr c1;
  int sign1 = 0;
  if (!matchLinearOffset(innerVal, x, c1, sign1))
    return failure();
  if (x.getType() != resultType)
    return failure();

  uint64_t d1 = static_cast<uint64_t>(c1.getDen());
  uint64_t d2 = static_cast<uint64_t>(c2.getDen());
  uint64_t g = std::gcd(d1, d2);
  __int128 num = static_cast<__int128>(sign1) * c1.getNum() * static_cast<__int128>(d2 / g) +
                 static_cast<__int128>(sign2) * c2.getNum() * static_cast<__int128>(d1 / g);
  __int128 den = static_cast<__int128>(d1 / g) * static_cast<__int128>(d2);

  if (num == 0) {
    rewriter.replaceOp(op, x);
    return success();
  }

  MLIRContext *ctx = op->getContext();
  if (num > 0) {
    // Fallback when -num overflows int64_t (i.e. num == INT64_MIN over den == 1): emit x + c.
  auto rat = makeReducedRat(ctx, num, den);
    if (!rat)
      return failure();
    auto cOp = rewriter.create<ConstOp>(op->getLoc(), RealType::get(ctx), *rat);
    rewriter.replaceOpWithNewOp<AddOp>(op, resultType, x, cOp);
    return success();
  }

  if (auto negRat = makeReducedRat(ctx, -num, den)) {
    auto cOp = rewriter.create<ConstOp>(op->getLoc(), RealType::get(ctx), *negRat);
    rewriter.replaceOpWithNewOp<SubOp>(op, resultType, x, cOp);
    return success();
  }

  // Fallback when -num overflows int64_t (i.e. num == INT64_MIN over den == 1): emit x + c.
  auto rat = makeReducedRat(ctx, num, den);
  if (!rat)
    return failure();
  auto cOp = rewriter.create<ConstOp>(op->getLoc(), RealType::get(ctx), *rat);
  rewriter.replaceOpWithNewOp<AddOp>(op, resultType, x, cOp);
  return success();
}

struct AddZeroIdentityPattern : OpRewritePattern<AddOp> {
  using OpRewritePattern::OpRewritePattern;
  LogicalResult matchAndRewrite(AddOp op, PatternRewriter &rewriter) const override {
    if (isZeroConstOrVec(op.getRhs()) && op.getLhs().getType() == op.getType()) {
      rewriter.replaceOp(op, op.getLhs());
      return success();
    }
    if (isZeroConstOrVec(op.getLhs()) && op.getRhs().getType() == op.getType()) {
      rewriter.replaceOp(op, op.getRhs());
      return success();
    }
    return failure();
  }
};

struct SubZeroIdentityPattern : OpRewritePattern<SubOp> {
  using OpRewritePattern::OpRewritePattern;
  LogicalResult matchAndRewrite(SubOp op, PatternRewriter &rewriter) const override {
    if (isZeroConstOrVec(op.getRhs()) && op.getLhs().getType() == op.getType()) {
      rewriter.replaceOp(op, op.getLhs());
      return success();
    }
    return failure();
  }
};

struct AddCombineConstPattern : OpRewritePattern<AddOp> {
  using OpRewritePattern::OpRewritePattern;
  LogicalResult matchAndRewrite(AddOp op, PatternRewriter &rewriter) const override {
    if (!isScalarType(op.getType()))
      return failure();
    if (auto c2 = getConstRat(op.getRhs())) {
      if (succeeded(rewriteLinearCombine(op, op.getType(), op.getLhs(), 1, *c2, rewriter)))
        return success();
    }
    if (auto c2 = getConstRat(op.getLhs())) {
      if (succeeded(rewriteLinearCombine(op, op.getType(), op.getRhs(), 1, *c2, rewriter)))
        return success();
    }
    return failure();
  }
};

struct SubCombineConstPattern : OpRewritePattern<SubOp> {
  using OpRewritePattern::OpRewritePattern;
  LogicalResult matchAndRewrite(SubOp op, PatternRewriter &rewriter) const override {
    if (!isScalarType(op.getType()))
      return failure();
    if (auto c2 = getConstRat(op.getRhs()))
      return rewriteLinearCombine(op, op.getType(), op.getLhs(), -1, *c2, rewriter);
    return failure();
  }
};

struct VDistRewritesPass : PassWrapper<VDistRewritesPass, OperationPass<func::FuncOp>> {
  MLIR_DEFINE_EXPLICIT_INTERNAL_INLINE_TYPE_ID(VDistRewritesPass)

  StringRef getArgument() const final { return "vdist-rewrites"; }
  StringRef getDescription() const final {
    return "Apply Stage 3 strict_op-sound algebraic rewrites (x +- 0 and (x +- c1) +- c2)";
  }
  void getDependentDialects(DialectRegistry &registry) const override { registry.insert<VDistDialect>(); }

  void runOnOperation() override {
    RewritePatternSet patterns(&getContext());
    patterns.add<AddZeroIdentityPattern, SubZeroIdentityPattern, AddCombineConstPattern, SubCombineConstPattern>(
        &getContext());
    if (failed(applyPatternsAndFoldGreedily(getOperation(), std::move(patterns))))
      signalPassFailure();
  }
};

} // namespace

void spec_compiler::registerVDistRewrites() { PassRegistration<VDistRewritesPass>(); }
