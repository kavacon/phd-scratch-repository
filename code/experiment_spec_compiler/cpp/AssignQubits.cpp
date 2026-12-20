// Physical qubit pool assignment pass `--vreg-assign-qubits` for the `vreg` dialect.
//
// Walks straight-line `vreg` operations in program order, assigns physical pool indices
// `0 .. pool-1` to each allocating op (`prep_const`, `prep_dist`, `add`, `sub`, `mul`),
// reuses freed qubits strictly only after `vreg.release`, populates `qubits = array<i64: ...>`,
// inserts `"vreg.pool"() <{qubits = P : i64}> : () -> ()` at the start of `main`, and
// enforces an optional positive qubit budget.

#include "ValueReg.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Pass/Pass.h"
#include "llvm/ADT/DenseMap.h"
#include <set>

using namespace mlir;
using namespace spec_compiler::vreg;

namespace {

int64_t resolveBudget(func::FuncOp func, int64_t cliBudget) {
  if (cliBudget > 0)
    return cliBudget;
  if (auto attr = func->getAttrOfType<IntegerAttr>("vreg.budget"))
    return attr.getInt();
  if (auto mod = func->getParentOfType<ModuleOp>()) {
    if (auto mattr = mod->getAttrOfType<IntegerAttr>("vreg.budget"))
      return mattr.getInt();
  }
  return 0;
}

struct VRegAssignQubits : PassWrapper<VRegAssignQubits, OperationPass<func::FuncOp>> {
  MLIR_DEFINE_EXPLICIT_INTERNAL_INLINE_TYPE_ID(VRegAssignQubits)
  VRegAssignQubits() = default;
  VRegAssignQubits(const VRegAssignQubits &other) : PassWrapper(other) {}

  Option<int64_t> budget{*this, "budget", llvm::cl::desc("optional positive finite qubit budget"),
                         llvm::cl::init(0)};

  StringRef getArgument() const final { return "vreg-assign-qubits"; }
  StringRef getDescription() const final {
    return "Assign physical pool qubits to vreg operations and insert vreg.pool";
  }
  void getDependentDialects(DialectRegistry &registry) const override { registry.insert<VRegDialect>(); }

  void runOnOperation() override {
    func::FuncOp func = getOperation();
    if (!func.getBody().hasOneBlock()) {
      func.emitOpError("vreg-assign-qubits requires a single-block function");
      return signalPassFailure();
    }

    Block &block = func.getBody().front();
    std::set<int64_t> freeQubits;
    DenseMap<int64_t, SmallVector<int64_t>> liveRegQubits;
    int64_t nextQubit = 0;

    OpBuilder builder(func.getContext());

    auto allocateQubits = [&](Operation *op, int64_t reg, int64_t width) -> LogicalResult {
      if (liveRegQubits.contains(reg))
        return op->emitOpError("register ") << reg << " is already live";
      SmallVector<int64_t> assigned;
      assigned.reserve(width);
      for (int64_t k = 0; k < width; ++k) {
        if (!freeQubits.empty()) {
          int64_t q = *freeQubits.begin();
          freeQubits.erase(freeQubits.begin());
          assigned.push_back(q);
        } else {
          assigned.push_back(nextQubit++);
        }
      }
      op->setAttr("qubits", builder.getDenseI64ArrayAttr(assigned));
      liveRegQubits[reg] = std::move(assigned);
      return success();
    };

    auto requireLive = [&](Operation *op, int64_t reg) -> LogicalResult {
      if (!liveRegQubits.contains(reg))
        return op->emitOpError("register ") << reg << " is not live";
      return success();
    };

    for (Operation &opRef : block) {
      Operation *op = &opRef;
      if (isa<PoolOp>(op))
        return (void)(op->emitOpError("vreg.pool already present before vreg-assign-qubits"), signalPassFailure());

      if (auto pc = dyn_cast<PrepConstOp>(op)) {
        if (failed(allocateQubits(op, pc.getReg(), pc.getWidth())))
          return signalPassFailure();
      } else if (auto pd = dyn_cast<PrepDistOp>(op)) {
        if (failed(allocateQubits(op, pd.getReg(), pd.getWidth())))
          return signalPassFailure();
      } else if (isa<AddOp, SubOp, MulOp>(op)) {
        int64_t dst = op->getAttrOfType<IntegerAttr>("dst").getInt();
        int64_t lhs = op->getAttrOfType<IntegerAttr>("lhs").getInt();
        int64_t rhs = op->getAttrOfType<IntegerAttr>("rhs").getInt();
        int64_t width = op->getAttrOfType<IntegerAttr>("width").getInt();
        if (failed(requireLive(op, lhs)) || failed(requireLive(op, rhs)) ||
            failed(allocateQubits(op, dst, width)))
          return signalPassFailure();
      } else if (isa<AddInplaceOp, SubInplaceOp>(op)) {
        int64_t target = op->getAttrOfType<IntegerAttr>("target").getInt();
        int64_t amount = op->getAttrOfType<IntegerAttr>("amount").getInt();
        if (failed(requireLive(op, target)) || failed(requireLive(op, amount)))
          return signalPassFailure();
      } else if (isa<AddConstInplaceOp, SubConstInplaceOp>(op)) {
        int64_t target = op->getAttrOfType<IntegerAttr>("target").getInt();
        if (failed(requireLive(op, target)))
          return signalPassFailure();
      } else if (auto rel = dyn_cast<ReleaseOp>(op)) {
        auto it = liveRegQubits.find(rel.getReg());
        if (it == liveRegQubits.end()) {
          rel.emitOpError("cannot release unallocated or already-released register ") << rel.getReg();
          return signalPassFailure();
        }
        for (int64_t q : it->second)
          freeQubits.insert(q);
        liveRegQubits.erase(it);
      } else if (auto ret = dyn_cast<ReturnOp>(op)) {
        if (failed(requireLive(op, ret.getReg())))
          return signalPassFailure();
      } else {
        op->emitOpError("unsupported operation in vreg-assign-qubits: ") << op->getName();
        return signalPassFailure();
      }
    }

    int64_t effectiveBudget = resolveBudget(func, budget);
    if (effectiveBudget > 0 && nextQubit > effectiveBudget) {
      func.emitOpError("assigned physical qubit pool size ") << nextQubit << " exceeds budget of " << effectiveBudget;
      return signalPassFailure();
    }

    builder.setInsertionPointToStart(&block);
    builder.create<PoolOp>(func.getLoc(), builder.getI64IntegerAttr(nextQubit));
  }
};

} // namespace

void spec_compiler::registerVRegAssignQubits() { PassRegistration<VRegAssignQubits>(); }
