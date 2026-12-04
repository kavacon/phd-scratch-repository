// History-replay pass `--resolve-vdist-instances` for the `vdist` dialect.
//
// Each `vdist.instance %x` marks an independent re-preparation of the computed RV `%x`.
// Processing `vdist.instance` ops in topological (program) order, we collect the backward
// slice of non-constant `vdist` ops feeding `%x` (cloning every pure op and leaf `vdist.dist`
// onto fresh `vdist.dist` allocations, while sharing deterministic `vdist.const` ops),
// replace uses of the instance with the replayed root, erase the instance, and remove any
// newly-dead ops from the original slice.

#include "Dialects.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/MemRef/IR/MemRef.h"
#include "mlir/IR/IRMapping.h"
#include "mlir/Pass/Pass.h"
#include "mlir/Pass/PassManager.h"
#include "mlir/Transforms/Passes.h"
#include "llvm/ADT/SetVector.h"

using namespace mlir;
using namespace spec_compiler::vdist;

namespace {

void collectHistory(Value value, SetVector<Operation *> &history) {
  Operation *def = value.getDefiningOp();
  if (!def || !isa<VDistDialect>(def->getDialect()) || isa<ConstOp>(def) || history.contains(def))
    return;
  for (Value operand : def->getOperands())
    collectHistory(operand, history);
  history.insert(def);
}

struct ResolveVDistInstances : PassWrapper<ResolveVDistInstances, OperationPass<func::FuncOp>> {
  MLIR_DEFINE_EXPLICIT_INTERNAL_INLINE_TYPE_ID(ResolveVDistInstances)
  ResolveVDistInstances() = default;
  ResolveVDistInstances(const ResolveVDistInstances &other) : PassWrapper(other) {}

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
      collectHistory(instance.getInput(), history);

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

// Promote rank-0 memref.alloca slots of vdist types (upstream Mem2Reg skips custom
// dialect element types because memref::AllocaOp::getPromotableSlots requires
// Builder::getZeroAttr(elemType) != nullptr).
struct VDistMem2Reg : PassWrapper<VDistMem2Reg, OperationPass<>> {
  MLIR_DEFINE_EXPLICIT_INTERNAL_INLINE_TYPE_ID(VDistMem2Reg)
  StringRef getArgument() const final { return "mem2reg"; }
  StringRef getDescription() const final {
    return "Promote memref.alloca slots (including vdist types) into SSA values";
  }

  void runOnOperation() override {
    OpPassManager pm(getOperation()->getName());
    pm.addPass(mlir::createMem2Reg());
    if (failed(runPipeline(pm, getOperation()))) {
      signalPassFailure();
      return;
    }

    SmallVector<memref::AllocaOp> allocas;
    getOperation()->walk([&](memref::AllocaOp op) { allocas.push_back(op); });

    for (memref::AllocaOp alloca : allocas) {
      auto memTy = alloca.getType();
      if (memTy.getRank() != 0 || !isa<VDistDialect>(&memTy.getElementType().getDialect()))
        continue;

      Block *block = alloca->getBlock();
      bool promotable = true;
      for (Operation *user : alloca->getUsers()) {
        if (user->getBlock() != block) {
          promotable = false;
          break;
        }
        if (auto load = dyn_cast<memref::LoadOp>(user)) {
          if (load.getMemRef() != alloca.getResult() || !load.getIndices().empty()) {
            promotable = false;
            break;
          }
        } else if (auto store = dyn_cast<memref::StoreOp>(user)) {
          if (store.getMemRef() != alloca.getResult() || !store.getIndices().empty()) {
            promotable = false;
            break;
          }
        } else {
          promotable = false;
          break;
        }
      }
      if (!promotable)
        continue;

      Value current;
      SmallVector<std::pair<memref::LoadOp, Value>> replacements;
      SmallVector<memref::StoreOp> stores;
      for (Operation &op : *block) {
        if (auto store = dyn_cast<memref::StoreOp>(&op)) {
          if (store.getMemRef() == alloca.getResult()) {
            current = store.getValueToStore();
            stores.push_back(store);
          }
        } else if (auto load = dyn_cast<memref::LoadOp>(&op)) {
          if (load.getMemRef() == alloca.getResult()) {
            if (!current) {
              promotable = false;
              break;
            }
            replacements.push_back({load, current});
          }
        }
      }
      if (!promotable)
        continue;

      for (auto [load, val] : replacements) {
        load.getResult().replaceAllUsesWith(val);
        load.erase();
      }
      for (memref::StoreOp store : stores)
        store.erase();
      alloca.erase();
    }
  }
};

} // namespace

void spec_compiler::registerVDistMem2Reg() { PassRegistration<VDistMem2Reg>(); }
void spec_compiler::registerVDistInstances() { PassRegistration<ResolveVDistInstances>(); }
