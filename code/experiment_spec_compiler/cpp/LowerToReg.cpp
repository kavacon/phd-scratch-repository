// Lowering pass `--vdist-to-vreg` from scalar integer `vdist` IR to finite-width `vreg` IR.
//
// Validates integer-only constants (den == 1), integer range laws ("lo..hi", lo < hi),
// and absence of division, unresolved vdist.instance, vectors, or control flow.
// Computes exact [min, max] intervals in __int128, minimal signed two's-complement bitwidths
// (<= 62), collapses last-use add/sub into in-place / const-immediate updates (guarding
// self-aliasing), applies union-find register sharing, and emits () -> () vreg operations.

#include "ValueDist.h"
#include "ValueReg.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Pass/Pass.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include <algorithm>
#include <cstdint>
#include <limits>
#include <optional>

using namespace mlir;

namespace {

struct Interval {
  __int128 lo;
  __int128 hi;
};

bool parseStrictSignedInt(StringRef text, int64_t &out) {
  text = text.trim();
  if (text.empty())
    return false;
  bool neg = false;
  if (text.front() == '-') {
    neg = true;
    text = text.drop_front();
  }
  if (text.empty())
    return false;

  __int128 acc = 0;
  for (char ch : text) {
    if (ch < '0' || ch > '9')
      return false;
    acc = acc * 10 + (ch - '0');
    if (acc > static_cast<__int128>(std::numeric_limits<int64_t>::max()) + 1)
      return false;
  }
  __int128 signedVal = neg ? -acc : acc;
  if (signedVal < std::numeric_limits<int64_t>::min() ||
      signedVal > std::numeric_limits<int64_t>::max())
    return false;
  out = static_cast<int64_t>(signedVal);
  return true;
}

bool parseIntRange(StringRef law, int64_t &lo, int64_t &hi) {
  auto [lhs, rhs] = law.split("..");
  if (rhs.empty() && !law.contains(".."))
    return false;
  if (!parseStrictSignedInt(lhs, lo) || !parseStrictSignedInt(rhs, hi))
    return false;
  return lo < hi;
}

std::optional<int64_t> minSignedBits62(__int128 lo, __int128 hi) {
  for (int64_t w = 1; w <= 62; ++w) {
    __int128 minVal = -(__int128(1) << (w - 1));
    __int128 maxVal = (__int128(1) << (w - 1)) - 1;
    if (lo >= minVal && hi <= maxVal)
      return w;
  }
  return std::nullopt;
}

Interval mulInterval(const Interval &a, const Interval &b) {
  __int128 p1 = a.lo * b.lo;
  __int128 p2 = a.lo * b.hi;
  __int128 p3 = a.hi * b.lo;
  __int128 p4 = a.hi * b.hi;
  return {std::min({p1, p2, p3, p4}), std::max({p1, p2, p3, p4})};
}

enum class LowerKind {
  PrepConst,
  PrepDist,
  OutOfPlaceAdd,
  OutOfPlaceSub,
  OutOfPlaceMul,
  InplaceAdd,
  InplaceSub,
  ConstInplaceAdd,
  ConstInplaceSub,
  Return,
};

struct LowerPlan {
  LowerKind kind;
  Value target;
  Value amount;
  int64_t imm = 0;
  int64_t lo = 0;
  int64_t hi = 0;
};

bool hasNoLaterUses(Value v, Operation *op) {
  return llvm::all_of(v.getUsers(), [&](Operation *user) {
    return user == op || (user->getBlock() == op->getBlock() && user->isBeforeInBlock(op));
  });
}

struct VDistToVReg : PassWrapper<VDistToVReg, OperationPass<func::FuncOp>> {
  MLIR_DEFINE_EXPLICIT_INTERNAL_INLINE_TYPE_ID(VDistToVReg)

  StringRef getArgument() const final { return "vdist-to-vreg"; }
  StringRef getDescription() const final {
    return "Lower scalar integer vdist IR to finite-width linear vreg IR";
  }
  void getDependentDialects(DialectRegistry &registry) const override {
    registry.insert<spec_compiler::vdist::VDistDialect, spec_compiler::vreg::VRegDialect>();
  }

  void runOnOperation() override {
    using namespace spec_compiler;
    func::FuncOp func = getOperation();
    if (!func.getBody().hasOneBlock()) {
      func.emitOpError("vdist-to-vreg requires a single-block straight-line function");
      return signalPassFailure();
    }

    Block &block = func.getBody().front();
    if (block.getNumArguments() != 0) {
      func.emitOpError("vdist-to-vreg does not support block arguments");
      return signalPassFailure();
    }

    // 1. Validate operations and compute exact [lo, hi] intervals + widths <= 62.
    DenseMap<Value, Interval> intervals;
    DenseMap<Value, int64_t> valueWidths;
    SmallVector<Operation *> ops;
    bool sawReturn = false;

    for (Operation &opRef : block) {
      Operation *op = &opRef;
      ops.push_back(op);

      if (auto c = dyn_cast<vdist::ConstOp>(op)) {
        vdist::RatAttr rat = c.getValue();
        if (rat.getDen() != 1) {
          c.emitOpError("non-integer constant denominator ") << rat.getDen() << " is unsupported in vreg";
          return signalPassFailure();
        }
        __int128 val = static_cast<__int128>(rat.getNum());
        intervals[c.getResult()] = {val, val};
      } else if (auto d = dyn_cast<vdist::DistOp>(op)) {
        int64_t lo = 0, hi = 0;
        if (!parseIntRange(d.getLaw(), lo, hi)) {
          d.emitOpError("distribution law '") << d.getLaw() << "' must be integer range lo..hi with lo < hi";
          return signalPassFailure();
        }
        intervals[d.getResult()] = {static_cast<__int128>(lo), static_cast<__int128>(hi) - 1};
      } else if (isa<vdist::AddOp, vdist::SubOp, vdist::MulOp>(op)) {
        Value lhs = op->getOperand(0);
        Value rhs = op->getOperand(1);
        Value res = op->getResult(0);
        if (!vdist::isScalarType(lhs.getType()) || !vdist::isScalarType(rhs.getType()) ||
            !vdist::isScalarType(res.getType())) {
          op->emitOpError("vector types must be scalarized before vdist-to-vreg");
          return signalPassFailure();
        }
        auto lhsIt = intervals.find(lhs);
        auto rhsIt = intervals.find(rhs);
        if (lhsIt == intervals.end() || rhsIt == intervals.end()) {
          op->emitOpError("operand interval unavailable");
          return signalPassFailure();
        }
        const Interval &a = lhsIt->second;
        const Interval &b = rhsIt->second;
        if (isa<vdist::AddOp>(op))
          intervals[res] = {a.lo + b.lo, a.hi + b.hi};
        else if (isa<vdist::SubOp>(op))
          intervals[res] = {a.lo - b.hi, a.hi - b.lo};
        else
          intervals[res] = mulInterval(a, b);
      } else if (auto ret = dyn_cast<vdist::ReturnOp>(op)) {
        if (!vdist::isScalarType(ret.getValue().getType()) || !intervals.contains(ret.getValue())) {
          ret.emitOpError("return operand must be a lowered scalar vdist value");
          return signalPassFailure();
        }
        sawReturn = true;
      } else {
        op->emitOpError("unsupported operation for vdist-to-vreg: ") << op->getName();
        return signalPassFailure();
      }

      for (Value res : op->getResults()) {
        const Interval &iv = intervals[res];
        std::optional<int64_t> w = minSignedBits62(iv.lo, iv.hi);
        if (!w) {
          op->emitOpError("value interval exceeds maximum 62-bit signed two's-complement width");
          return signalPassFailure();
        }
        valueWidths[res] = *w;
      }
    }

    if (!sawReturn || !isa<vdist::ReturnOp>(block.getTerminator())) {
      func.emitOpError("function must terminate with vdist.return");
      return signalPassFailure();
    }

    // 2. Choose in-place / immediate lowering and build union-find register groups.
    DenseMap<Value, Value> ufParent;
    auto findRoot = [&](Value v) {
      ufParent.try_emplace(v, v);
      Value cur = v;
      while (ufParent[cur] != cur)
        cur = ufParent[cur];
      while (ufParent[v] != cur) {
        Value next = ufParent[v];
        ufParent[v] = cur;
        v = next;
      }
      return cur;
    };
    auto unite = [&](Value child, Value parent) {
      Value rc = findRoot(child);
      Value rp = findRoot(parent);
      ufParent[rc] = rp;
    };
    auto canUpdateInPlace = [&](Value target, Value other, Operation *op) {
      return target != other && hasNoLaterUses(target, op) && findRoot(target) != findRoot(other);
    };

    DenseMap<Operation *, LowerPlan> plans;
    DenseSet<Operation *> constNeedsReg;

    for (Operation *op : ops) {
      if (auto c = dyn_cast<vdist::ConstOp>(op)) {
        plans[op] = {LowerKind::PrepConst, c.getResult(), Value(), c.getValue().getNum(), 0, 0};
      } else if (auto d = dyn_cast<vdist::DistOp>(op)) {
        int64_t lo = 0, hi = 0;
        parseIntRange(d.getLaw(), lo, hi);
        plans[op] = {LowerKind::PrepDist, d.getResult(), Value(), 0, lo, hi};
      } else if (auto add = dyn_cast<vdist::AddOp>(op)) {
        Value lhs = add.getLhs();
        Value rhs = add.getRhs();
        auto lhsConst = lhs.getDefiningOp<vdist::ConstOp>();
        auto rhsConst = rhs.getDefiningOp<vdist::ConstOp>();

        if (rhsConst && canUpdateInPlace(lhs, rhs, add)) {
          plans[op] = {LowerKind::ConstInplaceAdd, lhs, Value(), rhsConst.getValue().getNum(), 0, 0};
          unite(add.getResult(), lhs);
        } else if (lhsConst && canUpdateInPlace(rhs, lhs, add)) {
          plans[op] = {LowerKind::ConstInplaceAdd, rhs, Value(), lhsConst.getValue().getNum(), 0, 0};
          unite(add.getResult(), rhs);
        } else if (canUpdateInPlace(lhs, rhs, add)) {
          plans[op] = {LowerKind::InplaceAdd, lhs, rhs, 0, 0, 0};
          if (rhsConst)
            constNeedsReg.insert(rhsConst);
          unite(add.getResult(), lhs);
        } else if (canUpdateInPlace(rhs, lhs, add)) {
          plans[op] = {LowerKind::InplaceAdd, rhs, lhs, 0, 0, 0};
          if (lhsConst)
            constNeedsReg.insert(lhsConst);
          unite(add.getResult(), rhs);
        } else {
          plans[op] = {LowerKind::OutOfPlaceAdd, add.getResult(), Value(), 0, 0, 0};
          if (lhsConst)
            constNeedsReg.insert(lhsConst);
          if (rhsConst)
            constNeedsReg.insert(rhsConst);
        }
      } else if (auto sub = dyn_cast<vdist::SubOp>(op)) {
        Value lhs = sub.getLhs();
        Value rhs = sub.getRhs();
        auto lhsConst = lhs.getDefiningOp<vdist::ConstOp>();
        auto rhsConst = rhs.getDefiningOp<vdist::ConstOp>();

        if (rhsConst && canUpdateInPlace(lhs, rhs, sub)) {
          plans[op] = {LowerKind::ConstInplaceSub, lhs, Value(), rhsConst.getValue().getNum(), 0, 0};
          unite(sub.getResult(), lhs);
        } else if (canUpdateInPlace(lhs, rhs, sub)) {
          plans[op] = {LowerKind::InplaceSub, lhs, rhs, 0, 0, 0};
          if (rhsConst)
            constNeedsReg.insert(rhsConst);
          unite(sub.getResult(), lhs);
        } else {
          plans[op] = {LowerKind::OutOfPlaceSub, sub.getResult(), Value(), 0, 0, 0};
          if (lhsConst)
            constNeedsReg.insert(lhsConst);
          if (rhsConst)
            constNeedsReg.insert(rhsConst);
        }
      } else if (auto mul = dyn_cast<vdist::MulOp>(op)) {
        plans[op] = {LowerKind::OutOfPlaceMul, mul.getResult(), Value(), 0, 0, 0};
        if (auto lhsConst = mul.getLhs().getDefiningOp<vdist::ConstOp>())
          constNeedsReg.insert(lhsConst);
        if (auto rhsConst = mul.getRhs().getDefiningOp<vdist::ConstOp>())
          constNeedsReg.insert(rhsConst);
      } else if (auto ret = dyn_cast<vdist::ReturnOp>(op)) {
        plans[op] = {LowerKind::Return, ret.getValue(), Value(), 0, 0, 0};
        if (auto c = ret.getValue().getDefiningOp<vdist::ConstOp>())
          constNeedsReg.insert(c);
      }
    }

    // If any ConstOp was chosen as target of an in-place op, it also needs a register.
    for (Operation *op : ops) {
      const LowerPlan &plan = plans[op];
      if (plan.kind == LowerKind::InplaceAdd || plan.kind == LowerKind::InplaceSub ||
          plan.kind == LowerKind::ConstInplaceAdd || plan.kind == LowerKind::ConstInplaceSub) {
        if (auto c = plan.target.getDefiningOp<vdist::ConstOp>())
          constNeedsReg.insert(c);
      }
    }

    // 3. Compute register width = max width of all values sharing that root.
    DenseMap<Value, int64_t> regWidths;
    for (Operation *op : ops) {
      if (auto c = dyn_cast<vdist::ConstOp>(op)) {
        if (!constNeedsReg.contains(c))
          continue;
      }
      for (Value res : op->getResults()) {
        Value root = findRoot(res);
        regWidths[root] = std::max(regWidths[root], valueWidths[res]);
      }
    }

    // 4. Emit vreg operations in program order with dense 0..N-1 register numbering.
    DenseMap<Value, int64_t> regIds;
    int64_t nextRegId = 0;
    auto getOrAssignReg = [&](Value v) -> int64_t {
      Value root = findRoot(v);
      auto [it, inserted] = regIds.try_emplace(root, nextRegId);
      if (inserted)
        ++nextRegId;
      return it->second;
    };
    auto getRegWidth = [&](Value v) -> int64_t { return regWidths[findRoot(v)]; };

    OpBuilder builder(&block, block.begin());
    DenseI64ArrayAttr emptyQubits = builder.getDenseI64ArrayAttr({});

    auto emitOutOfPlace = [&](auto tag, Location loc, Operation *op) {
      using VRegOp = decltype(tag);
      builder.create<VRegOp>(loc, getOrAssignReg(op->getResult(0)), getOrAssignReg(op->getOperand(0)),
                             emptyQubits, getOrAssignReg(op->getOperand(1)), getRegWidth(op->getResult(0)));
    };
    auto emitInplace = [&](auto tag, Location loc, const LowerPlan &plan) {
      using VRegOp = decltype(tag);
      builder.create<VRegOp>(loc, getOrAssignReg(plan.amount), getOrAssignReg(plan.target),
                             getRegWidth(plan.target));
    };
    auto emitConstInplace = [&](auto tag, Location loc, const LowerPlan &plan) {
      using VRegOp = decltype(tag);
      builder.create<VRegOp>(loc, plan.imm, getOrAssignReg(plan.target), getRegWidth(plan.target));
    };

    for (Operation *op : ops) {
      Location loc = op->getLoc();
      const LowerPlan &plan = plans[op];
      switch (plan.kind) {
      case LowerKind::PrepConst: {
        if (!constNeedsReg.contains(op))
          break;
        builder.create<vreg::PrepConstOp>(loc, emptyQubits, getOrAssignReg(plan.target), plan.imm,
                                          getRegWidth(plan.target));
        break;
      }
      case LowerKind::PrepDist: {
        builder.create<vreg::PrepDistOp>(loc, emptyQubits, getOrAssignReg(plan.target), plan.lo, plan.hi,
                                         getRegWidth(plan.target));
        break;
      }
      case LowerKind::OutOfPlaceAdd:
        emitOutOfPlace(vreg::AddOp{}, loc, op);
        break;
      case LowerKind::OutOfPlaceSub:
        emitOutOfPlace(vreg::SubOp{}, loc, op);
        break;
      case LowerKind::OutOfPlaceMul:
        emitOutOfPlace(vreg::MulOp{}, loc, op);
        break;
      case LowerKind::InplaceAdd:
        emitInplace(vreg::AddInplaceOp{}, loc, plan);
        break;
      case LowerKind::InplaceSub:
        emitInplace(vreg::SubInplaceOp{}, loc, plan);
        break;
      case LowerKind::ConstInplaceAdd:
        emitConstInplace(vreg::AddConstInplaceOp{}, loc, plan);
        break;
      case LowerKind::ConstInplaceSub:
        emitConstInplace(vreg::SubConstInplaceOp{}, loc, plan);
        break;
      case LowerKind::Return:
        builder.create<vreg::ReturnOp>(loc, getOrAssignReg(plan.target));
        break;
      }
    }

    for (Operation *op : llvm::reverse(ops))
      op->erase();

    func.setType(FunctionType::get(func.getContext(), {}, {}));
  }
};

} // namespace

void spec_compiler::registerVDistToVReg() { PassRegistration<VDistToVReg>(); }
