// Reversibility-checked uncomputation pass `--vreg-schedule-release`.
//
// Inserts `vreg.release` strictly only when a register is reversibly uncomputable and safe:
//   - Not the returned output register.
//   - Past its last use (t >= lastUse(r)).
//   - Every writer's input registers are still held (not released) and unmutated since that write
//     (t < nextMutation(input, writer.position)).
//   - For `vreg.prep_dist` roots, every register in transitive `closure(r)` has already been released.
// Supports `strategy=lazy|eager` and optional positive finite `budget=<N>`.

#include "ValueReg.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Pass/Pass.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include <algorithm>
#include <functional>
#include <limits>
#include <map>
#include <set>
#include <string>

using namespace mlir;
using namespace spec_compiler::vreg;

namespace {

constexpr int64_t UNBOUNDED = std::numeric_limits<int64_t>::max();

struct Writer {
  int64_t position;
  SmallVector<int64_t> inputs;
  bool prepares = false;
};

struct ProgramFacts {
  SmallVector<Operation *> ops;
  std::set<int64_t> registers;
  std::map<int64_t, int64_t> regWidth;
  std::map<int64_t, int64_t> firstDef;
  std::map<int64_t, int64_t> lastUse;
  std::map<int64_t, SmallVector<Writer>> writers;
  std::map<int64_t, SmallVector<int64_t>> mutations;
  std::map<int64_t, std::set<int64_t>> dependents;
  DenseSet<int64_t> output;
};

void recordRegUse(ProgramFacts &f, int64_t r, int64_t pos) {
  auto [it, inserted] = f.lastUse.try_emplace(r, pos);
  if (!inserted)
    it->second = std::max(it->second, pos);
}

LogicalResult collectProgramFacts(func::FuncOp func, ProgramFacts &f) {
  if (!func.getBody().hasOneBlock())
    return func.emitOpError("vreg-schedule-release requires a single-block function");

  Block &block = func.getBody().front();
  int64_t pos = 0;
  for (Operation &opRef : block) {
    Operation *op = &opRef;
    f.ops.push_back(op);

    if (isa<PoolOp, ReleaseOp>(op))
      return op->emitOpError("vreg.pool/vreg.release already present before vreg-schedule-release");

    if (auto pc = dyn_cast<PrepConstOp>(op)) {
      int64_t r = pc.getReg();
      f.registers.insert(r);
      f.regWidth[r] = pc.getWidth();
      f.firstDef.try_emplace(r, pos);
      recordRegUse(f, r, pos);
      f.writers[r].push_back({pos, {}, false});
    } else if (auto pd = dyn_cast<PrepDistOp>(op)) {
      int64_t r = pd.getReg();
      f.registers.insert(r);
      f.regWidth[r] = pd.getWidth();
      f.firstDef.try_emplace(r, pos);
      recordRegUse(f, r, pos);
      f.writers[r].push_back({pos, {}, true});
    } else if (isa<AddOp, SubOp, MulOp>(op)) {
      int64_t dst = op->getAttrOfType<IntegerAttr>("dst").getInt();
      int64_t lhs = op->getAttrOfType<IntegerAttr>("lhs").getInt();
      int64_t rhs = op->getAttrOfType<IntegerAttr>("rhs").getInt();
      int64_t w = op->getAttrOfType<IntegerAttr>("width").getInt();
      f.registers.insert(dst);
      f.regWidth[dst] = w;
      f.firstDef.try_emplace(dst, pos);
      recordRegUse(f, dst, pos);
      recordRegUse(f, lhs, pos);
      recordRegUse(f, rhs, pos);
      SmallVector<int64_t> inputs;
      inputs.push_back(lhs);
      if (rhs != lhs)
        inputs.push_back(rhs);
      f.writers[dst].push_back({pos, std::move(inputs), false});
    } else if (isa<AddInplaceOp, SubInplaceOp>(op)) {
      int64_t target = op->getAttrOfType<IntegerAttr>("target").getInt();
      int64_t amount = op->getAttrOfType<IntegerAttr>("amount").getInt();
      recordRegUse(f, target, pos);
      recordRegUse(f, amount, pos);
      f.mutations[target].push_back(pos);
      f.writers[target].push_back({pos, {amount}, false});
    } else if (isa<AddConstInplaceOp, SubConstInplaceOp>(op)) {
      int64_t target = op->getAttrOfType<IntegerAttr>("target").getInt();
      recordRegUse(f, target, pos);
      f.mutations[target].push_back(pos);
      f.writers[target].push_back({pos, {}, false});
    } else if (auto ret = dyn_cast<ReturnOp>(op)) {
      int64_t r = ret.getReg();
      recordRegUse(f, r, pos);
      f.output.insert(r);
    } else {
      return op->emitOpError("unsupported operation in vreg-schedule-release: ") << op->getName();
    }
    ++pos;
  }

  if (f.ops.empty() || !isa<ReturnOp>(f.ops.back()))
    return func.emitOpError("vreg function must terminate with vreg.return");

  for (const auto &[r, ws] : f.writers)
    for (const Writer &w : ws)
      for (int64_t inReg : w.inputs)
        f.dependents[inReg].insert(r);

  return success();
}

struct ScheduleResult {
  bool fits = true;
  int64_t failOp = -1;
  int64_t failOccupied = 0;
  std::map<int64_t, SmallVector<int64_t>> releaseAfter;
};

ScheduleResult computeSchedule(const ProgramFacts &f, bool eager, int64_t budget) {
  int64_t size = static_cast<int64_t>(f.ops.size());
  int64_t effectiveBudget = budget > 0 ? budget : UNBOUNDED;

  auto prepared = [&](int64_t r) {
    auto it = f.writers.find(r);
    if (it == f.writers.end())
      return false;
    return llvm::any_of(it->second, [](const Writer &w) { return w.prepares; });
  };

  auto latest = [&](int64_t r) {
    int64_t hi = size - 1;
    auto wit = f.writers.find(r);
    if (wit == f.writers.end())
      return hi;
    for (const Writer &w : wit->second) {
      for (int64_t inReg : w.inputs) {
        auto mit = f.mutations.find(inReg);
        if (mit == f.mutations.end())
          continue;
        auto nextMut = llvm::upper_bound(mit->second, w.position);
        if (nextMut != mit->second.end())
          hi = std::min(hi, *nextMut - 1);
      }
    }
    return hi;
  };

  std::map<int64_t, std::set<int64_t>> reach;
  std::function<const std::set<int64_t> &(int64_t)> closure = [&](int64_t r) -> const std::set<int64_t> & {
    auto found = reach.find(r);
    if (found != reach.end())
      return found->second;
    std::set<int64_t> all;
    if (auto it = f.dependents.find(r); it != f.dependents.end()) {
      for (int64_t d : it->second) {
        all.insert(d);
        const std::set<int64_t> &below = closure(d);
        all.insert(below.begin(), below.end());
      }
    }
    return reach[r] = std::move(all);
  };

  auto own = [&](int64_t r) {
    return f.output.contains(r) || latest(r) < f.lastUse.at(r);
  };

  std::map<int64_t, bool> never;
  auto impossible = [&](int64_t r) {
    auto found = never.find(r);
    if (found != never.end())
      return found->second;
    bool result = own(r);
    if (!result && prepared(r)) {
      for (int64_t d : closure(r))
        result |= own(d);
    }
    return never[r] = result;
  };

  DenseSet<int64_t> released;
  ScheduleResult res;

  auto valid = [&](int64_t r, int64_t t) {
    if (released.contains(r) || impossible(r) || t < f.lastUse.at(r) || t > latest(r))
      return false;
    if (auto wit = f.writers.find(r); wit != f.writers.end()) {
      for (const Writer &w : wit->second)
        for (int64_t inReg : w.inputs)
          if (released.contains(inReg))
            return false;
    }
    if (prepared(r)) {
      for (int64_t d : closure(r))
        if (!released.contains(d))
          return false;
    }
    return true;
  };

  auto waits = [&](int64_t r) {
    auto it = f.dependents.find(r);
    if (it == f.dependents.end())
      return false;
    for (int64_t d : it->second)
      if (!released.contains(d) && !impossible(d))
        return true;
    return false;
  };

  auto releaseReg = [&](int64_t r, int64_t t) {
    released.insert(r);
    if (t < size - 1)
      res.releaseAfter[t].push_back(r);
  };

  auto occupiedAt = [&](int64_t i) {
    int64_t total = 0;
    for (int64_t r : f.registers) {
      if (f.firstDef.at(r) <= i && !released.contains(r))
        total += f.regWidth.at(r);
    }
    return total;
  };

  for (int64_t i = 0; i < size; ++i) {
    if (eager && i > 0) {
      bool changed = true;
      while (changed) {
        changed = false;
        for (auto it = f.registers.rbegin(); it != f.registers.rend(); ++it) {
          if (valid(*it, i - 1) && !waits(*it)) {
            releaseReg(*it, i - 1);
            changed = true;
          }
        }
      }
    }

    while (occupiedAt(i) > effectiveBudget) {
      int64_t best = -1;
      for (int64_t r : f.registers) {
        if (i > 0 && valid(r, i - 1) && (best < 0 || f.regWidth.at(r) > f.regWidth.at(best)))
          best = r;
      }
      if (best < 0) {
        res.fits = false;
        res.failOp = i;
        res.failOccupied = occupiedAt(i);
        return res;
      }
      releaseReg(best, i - 1);
    }
  }

  return res;
}

struct VRegScheduleRelease : PassWrapper<VRegScheduleRelease, OperationPass<func::FuncOp>> {
  MLIR_DEFINE_EXPLICIT_INTERNAL_INLINE_TYPE_ID(VRegScheduleRelease)
  VRegScheduleRelease() = default;
  VRegScheduleRelease(const VRegScheduleRelease &other) : PassWrapper(other) {}

  Option<std::string> strategy{*this, "strategy", llvm::cl::desc("release strategy: lazy or eager"),
                               llvm::cl::init("lazy")};
  Option<int64_t> budget{*this, "budget", llvm::cl::desc("optional positive finite qubit budget"),
                         llvm::cl::init(0)};

  StringRef getArgument() const final { return "vreg-schedule-release"; }
  StringRef getDescription() const final {
    return "Schedule reversibility-checked vreg.release operations";
  }
  void getDependentDialects(DialectRegistry &registry) const override { registry.insert<VRegDialect>(); }

  void runOnOperation() override {
    func::FuncOp func = getOperation();
    if (strategy != "lazy" && strategy != "eager") {
      func.emitOpError("invalid vreg-schedule-release strategy '") << strategy << "'; expected lazy or eager";
      return signalPassFailure();
    }

    int64_t effectiveBudget = budget;
    if (effectiveBudget <= 0) {
      if (auto attr = func->getAttrOfType<IntegerAttr>("vreg.budget"))
        effectiveBudget = attr.getInt();
      else if (auto mod = func->getParentOfType<ModuleOp>())
        if (auto mattr = mod->getAttrOfType<IntegerAttr>("vreg.budget"))
          effectiveBudget = mattr.getInt();
    }

    ProgramFacts facts;
    if (failed(collectProgramFacts(func, facts)))
      return signalPassFailure();

    bool eager = (strategy == "eager");
    ScheduleResult schedule = computeSchedule(facts, eager, effectiveBudget);
    if (!schedule.fits && !eager) {
      // Lazy scheduling may have missed an earlier cutoff before an input mutation; retry eager.
      schedule = computeSchedule(facts, true, effectiveBudget);
    }

    if (!schedule.fits) {
      func.emitOpError("program requires ") << schedule.failOccupied << " qubits at operation " << schedule.failOp
                                          << " (" << facts.ops[schedule.failOp]->getName()
                                          << "), exceeding budget of " << effectiveBudget
                                          << " even after all safe releases";
      return signalPassFailure();
    }

    OpBuilder builder(func.getContext());
    for (const auto &[pos, regs] : schedule.releaseAfter) {
      Operation *anchor = facts.ops[pos];
      builder.setInsertionPointAfter(anchor);
      for (int64_t r : regs)
        builder.create<ReleaseOp>(anchor->getLoc(), r);
    }
  }
};

} // namespace

void spec_compiler::registerVRegScheduleRelease() { PassRegistration<VRegScheduleRelease>(); }
