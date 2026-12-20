// Vector scalarization pass `--vdist-scalarize` for the `vdist` dialect.
//
// Lowers post-`resolve-vdist-instances` straight-line `vdist.vec`, `vdist.extract`,
// `vdist.dot`, and vector-typed `vdist.add`/`sub`/`mul`/`div` ops into scalar `vdist`
// operations, then removes dead vector operations. Rejects control flow or remaining
// vector-typed values.

#include "ValueDist.h"
#include "ValueReg.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Pass/Pass.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/TypeSwitch.h"

using namespace mlir;
using namespace spec_compiler::vdist;

namespace {

Type scalarJoinType(Type a, Type b) {
  if (isa<RealType>(a) && isa<RealType>(b))
    return a;
  return DistType::get(a.getContext(), RealType::get(a.getContext()));
}

template <typename OpTy>
LogicalResult scalarizeElementwiseVecOp(OpTy op, DenseMap<Value, SmallVector<Value>> &scalarElems,
                                        SmallVectorImpl<Operation *> &deadVecOps) {
  auto resVec = dyn_cast<VecType>(op.getResult().getType());
  if (!resVec)
    return success();

  Value lhs = op.getLhs();
  Value rhs = op.getRhs();
  auto lhsIt = scalarElems.find(lhs);
  auto rhsIt = scalarElems.find(rhs);
  bool lhsIsVec = isa<VecType>(lhs.getType());
  bool rhsIsVec = isa<VecType>(rhs.getType());
  if ((lhsIsVec && lhsIt == scalarElems.end()) || (rhsIsVec && rhsIt == scalarElems.end())) {
    op.emitOpError("cannot scalarize vector operand without scalar element decomposition");
    return failure();
  }

  OpBuilder builder(op);
  Location loc = op.getLoc();
  ArrayRef<Type> elemTypes = resVec.getElements();
  SmallVector<Value> results;
  results.reserve(elemTypes.size());

  for (size_t i = 0; i < elemTypes.size(); ++i) {
    Value l = lhsIsVec ? lhsIt->second[i] : lhs;
    Value r = rhsIsVec ? rhsIt->second[i] : rhs;
    results.push_back(builder.create<OpTy>(loc, elemTypes[i], l, r).getResult());
  }

  scalarElems[op.getResult()] = std::move(results);
  deadVecOps.push_back(op);
  return success();
}

LogicalResult scalarizeDotOp(DotOp op, const DenseMap<Value, SmallVector<Value>> &scalarElems) {
  auto lhsIt = scalarElems.find(op.getLhs());
  auto rhsIt = scalarElems.find(op.getRhs());
  if (lhsIt == scalarElems.end() || rhsIt == scalarElems.end() ||
      lhsIt->second.size() != rhsIt->second.size() || lhsIt->second.empty()) {
    op.emitOpError("cannot scalarize vdist.dot without matching non-empty scalar vectors");
    return failure();
  }

  OpBuilder builder(op);
  Location loc = op.getLoc();
  const auto &ls = lhsIt->second;
  const auto &rs = rhsIt->second;

  Value acc = builder.create<MulOp>(loc, scalarJoinType(ls[0].getType(), rs[0].getType()), ls[0], rs[0]).getResult();
  for (size_t i = 1; i < ls.size(); ++i) {
    Value prod = builder.create<MulOp>(loc, scalarJoinType(ls[i].getType(), rs[i].getType()), ls[i], rs[i]).getResult();
    acc = builder.create<AddOp>(loc, scalarJoinType(acc.getType(), prod.getType()), acc, prod).getResult();
  }

  op.getResult().replaceAllUsesWith(acc);
  op.erase();
  return success();
}

struct VDistScalarize : PassWrapper<VDistScalarize, OperationPass<func::FuncOp>> {
  MLIR_DEFINE_EXPLICIT_INTERNAL_INLINE_TYPE_ID(VDistScalarize)

  StringRef getArgument() const final { return "vdist-scalarize"; }
  StringRef getDescription() const final {
    return "Lower vector vdist operations into scalar vdist operations";
  }
  void getDependentDialects(DialectRegistry &registry) const override { registry.insert<VDistDialect>(); }

  void runOnOperation() override {
    func::FuncOp func = getOperation();
    if (!func.getBody().hasOneBlock()) {
      func.emitOpError("vdist-scalarize requires a single-block straight-line function");
      return signalPassFailure();
    }

    Block &block = func.getBody().front();
    for (BlockArgument arg : block.getArguments()) {
      if (isa<VecType>(arg.getType())) {
        func.emitOpError("cannot scalarize vector block argument");
        return signalPassFailure();
      }
    }

    DenseMap<Value, SmallVector<Value>> scalarElems;
    SmallVector<Operation *> deadVecOps;

    for (Operation &opRef : llvm::make_early_inc_range(block)) {
      Operation *op = &opRef;
      LogicalResult status =
          llvm::TypeSwitch<Operation *, LogicalResult>(op)
              .Case<VecOp>([&](VecOp vec) {
                scalarElems[vec.getResult()].assign(vec.getElements().begin(), vec.getElements().end());
                deadVecOps.push_back(vec);
                return success();
              })
              .Case<ExtractOp>([&](ExtractOp extract) -> LogicalResult {
                auto it = scalarElems.find(extract.getVec());
                int64_t idx = extract.getIndex();
                if (it == scalarElems.end() || idx < 0 || static_cast<size_t>(idx) >= it->second.size())
                  return extract.emitOpError("cannot scalarize vdist.extract from unknown or out-of-range vector");
                extract.getResult().replaceAllUsesWith(it->second[static_cast<size_t>(idx)]);
                extract.erase();
                return success();
              })
              .Case<AddOp, SubOp, MulOp, DivOp>([&](auto arithOp) {
                return scalarizeElementwiseVecOp(arithOp, scalarElems, deadVecOps);
              })
              .Case<DotOp>([&](DotOp dot) { return scalarizeDotOp(dot, scalarElems); })
              .Default([](Operation *) { return success(); });
      if (failed(status))
        return signalPassFailure();
    }

    for (Operation *op : llvm::reverse(deadVecOps)) {
      if (!op->use_empty()) {
        op->emitOpError("vector operation still has live uses after scalarization");
        return signalPassFailure();
      }
      op->erase();
    }

    for (Operation &op : block) {
      for (Type t : op.getOperandTypes()) {
        if (isa<VecType>(t)) {
          op.emitOpError("remaining vector operand after scalarization");
          return signalPassFailure();
        }
      }
      for (Type t : op.getResultTypes()) {
        if (isa<VecType>(t)) {
          op.emitOpError("remaining vector result after scalarization");
          return signalPassFailure();
        }
      }
    }
  }
};

} // namespace

void spec_compiler::registerVDistScalarize() { PassRegistration<VDistScalarize>(); }
