// Rank-0 memref.alloca promotion pass `--mem2reg` for the `vdist` dialect.
//
// Runs stock MLIR mem2reg first, then promotes rank-0 memref.alloca slots of vdist types
// (skipped by upstream Mem2Reg because memref::AllocaOp::getPromotableSlots requires
// Builder::getZeroAttr(elemType) != nullptr).

#include "ValueDist.h"
#include "mlir/Dialect/MemRef/IR/MemRef.h"
#include "mlir/Pass/Pass.h"
#include "mlir/Pass/PassManager.h"
#include "mlir/Transforms/Passes.h"

using namespace mlir;
using namespace spec_compiler::vdist;

namespace {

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
