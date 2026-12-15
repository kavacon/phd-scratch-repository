// History-replay pass `--resolve-vdist-instances` for the `vdist` dialect.
//
// Each `vdist.instance %x` marks an independent re-preparation of the computed RV `%x`.
// Processing `vdist.instance` ops in topological (program) order, we collect the backward
// slice of non-constant `vdist` ops feeding `%x` (cloning every pure op and leaf `vdist.dist`
// onto fresh `vdist.dist` allocations, while sharing deterministic `vdist.const` ops),
// replace uses of the instance with the replayed root, erase the instance, and remove any
// newly-dead ops from the original slice.

#include "ValueDist.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/IRMapping.h"
#include "mlir/Pass/Pass.h"
#include "llvm/ADT/SetVector.h"

using namespace mlir;
using namespace spec_compiler::vdist;

namespace {

LogicalResult collectHistory(Value value, SetVector<Operation *> &history) {
  Operation *def = value.getDefiningOp();
  if (!def || !isa<VDistDialect>(def->getDialect()))
    return failure();
  if (isa<ConstOp>(def) || history.contains(def))
    return success();
  for (Value operand : def->getOperands()) {
    if (failed(collectHistory(operand, history)))
      return failure();
  }
  history.insert(def);
  return success();
}

struct ResolveVDistInstances : PassWrapper<ResolveVDistInstances, OperationPass<func::FuncOp>> {
  MLIR_DEFINE_EXPLICIT_INTERNAL_INLINE_TYPE_ID(ResolveVDistInstances)

  StringRef getArgument() const final { return "resolve-vdist-instances"; }
  StringRef getDescription() const final {
    return "Resolve vdist.instance ops via history replay over fresh leaf vdist.dist allocations";
  }
  void getDependentDialects(DialectRegistry &registry) const override { registry.insert<VDistDialect>(); }

  void runOnOperation() override {
    SmallVector<InstanceOp> instances;
    getOperation().walk([&](InstanceOp op) { instances.push_back(op); });

    for (InstanceOp instance : instances) {
      SetVector<Operation *> history;
      if (failed(collectHistory(instance.getInput(), history))) {
        instance.emitOpError("cannot replay non-vdist or block-argument input; ensure --mem2reg ran first");
        signalPassFailure();
        return;
      }

      if (instance.use_empty()) {
        instance.erase();
      } else {
        OpBuilder builder(instance);
        IRMapping mapping;
        for (Operation *op : history)
          builder.clone(*op, mapping);
        Value replayed = mapping.lookupOrDefault(instance.getInput());
        instance.getResult().replaceAllUsesWith(replayed);
        instance.erase();
      }

      for (Operation *op : llvm::reverse(history)) {
        if (op->use_empty())
          op->erase();
      }
    }
  }
};

} // namespace

void spec_compiler::registerVDistInstances() { PassRegistration<ResolveVDistInstances>(); }
