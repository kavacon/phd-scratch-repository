#include "ValueReg.h"
#include "llvm/ADT/DenseSet.h"
#include <limits>
#include <optional>

using namespace mlir;
using namespace spec_compiler::vreg;

#include "ValueRegDialect.cpp.inc"
#define GET_OP_CLASSES
#include "ValueRegOps.cpp.inc"

namespace {

std::optional<int64_t> findPoolSize(Operation *op) {
  auto func = op->getParentOfType<func::FuncOp>();
  if (!func)
    return std::nullopt;
  std::optional<int64_t> size;
  func.walk([&](PoolOp pool) {
    if (!size)
      size = pool.getQubits();
  });
  return size;
}

LogicalResult verifyWidth(Operation *op, int64_t width) {
  if (width < 1 || width > 64)
    return op->emitOpError("width must be in [1, 64], got ") << width;
  return success();
}

LogicalResult verifyQubitAllocation(Operation *op, ArrayRef<int64_t> qubits, int64_t width) {
  if (failed(verifyWidth(op, width)))
    return failure();

  std::optional<int64_t> poolSize = findPoolSize(op);
  if (poolSize && qubits.empty())
    return op->emitOpError("qubits must be populated when vreg.pool is present");
  if (qubits.empty())
    return success();

  if (static_cast<int64_t>(qubits.size()) != width)
    return op->emitOpError("qubits length ") << qubits.size() << " does not match width " << width;

  DenseSet<int64_t> seen;
  for (int64_t q : qubits) {
    if (q < 0)
      return op->emitOpError("qubit index must be non-negative, got ") << q;
    if (poolSize && q >= *poolSize)
      return op->emitOpError("qubit index ") << q << " exceeds pool size " << *poolSize;
    if (!seen.insert(q).second)
      return op->emitOpError("duplicate qubit index ") << q << " within operation";
  }
  return success();
}

template <typename Op>
LogicalResult verifyOutOfPlaceBinOp(Op op) {
  auto dst = static_cast<int64_t>(op.getDst());
  auto lhs = static_cast<int64_t>(op.getLhs());
  auto rhs = static_cast<int64_t>(op.getRhs());
  if (dst < 0 || lhs < 0 || rhs < 0)
    return op.emitOpError("register indices must be non-negative");
  if (dst == lhs || dst == rhs)
    return op.emitOpError("dst register ") << dst << " must differ from lhs and rhs";
  return verifyQubitAllocation(op, op.getQubits(), static_cast<int64_t>(op.getWidth()));
}

template <typename Op>
LogicalResult verifyInplaceBinOp(Op op) {
  auto amount = static_cast<int64_t>(op.getAmount());
  auto target = static_cast<int64_t>(op.getTarget());
  if (amount < 0 || target < 0)
    return op.emitOpError("register indices must be non-negative");
  if (target == amount)
    return op.emitOpError("target and amount must be distinct registers, got ") << target;
  return verifyWidth(op, static_cast<int64_t>(op.getWidth()));
}

template <typename Op>
LogicalResult verifyConstInplaceBinOp(Op op) {
  if (static_cast<int64_t>(op.getTarget()) < 0)
    return op.emitOpError("target register index must be non-negative");
  return verifyWidth(op, static_cast<int64_t>(op.getWidth()));
}

} // namespace

bool spec_compiler::vreg::fitsSignedWidth(__int128 value, int64_t width) {
  if (width < 1 || width > 64)
    return false;
  if (width == 64)
    return value >= std::numeric_limits<int64_t>::min() && value <= std::numeric_limits<int64_t>::max();
  __int128 lo = -(__int128(1) << (width - 1));
  __int128 hi = (__int128(1) << (width - 1)) - 1;
  return value >= lo && value <= hi;
}

void VRegDialect::initialize() {
  addOperations<
#define GET_OP_LIST
#include "ValueRegOps.cpp.inc"
      >();
}

LogicalResult PoolOp::verify() {
  auto qubits = static_cast<int64_t>(getQubits());
  if (qubits < 0)
    return emitOpError("pool qubits must be non-negative, got ") << qubits;
  if (auto func = (*this)->getParentOfType<func::FuncOp>()) {
    int count = 0;
    func.walk([&](PoolOp) { ++count; });
    if (count > 1)
      return emitOpError("at most one vreg.pool op is allowed per function");
  }
  return success();
}

LogicalResult PrepConstOp::verify() {
  if (static_cast<int64_t>(getReg()) < 0)
    return emitOpError("register index must be non-negative");
  auto w = static_cast<int64_t>(getWidth());
  auto val = static_cast<int64_t>(getValue());
  if (failed(verifyQubitAllocation(*this, getQubits(), w)))
    return failure();
  if (!fitsSignedWidth(val, w))
    return emitOpError("constant value ") << val << " does not fit in signed width " << w;
  return success();
}

LogicalResult PrepDistOp::verify() {
  if (static_cast<int64_t>(getReg()) < 0)
    return emitOpError("register index must be non-negative");
  auto start = static_cast<int64_t>(getStart());
  auto stop = static_cast<int64_t>(getStop());
  auto w = static_cast<int64_t>(getWidth());
  if (start >= stop)
    return emitOpError("range requires start < stop, got ") << start << ".." << stop;
  if (failed(verifyQubitAllocation(*this, getQubits(), w)))
    return failure();
  __int128 lo = static_cast<__int128>(start);
  __int128 hi = static_cast<__int128>(stop) - 1;
  if (!fitsSignedWidth(lo, w) || !fitsSignedWidth(hi, w))
    return emitOpError("range [") << start << ", " << stop << ") does not fit in signed width " << w;
  return success();
}

LogicalResult AddOp::verify() { return verifyOutOfPlaceBinOp(*this); }
LogicalResult SubOp::verify() { return verifyOutOfPlaceBinOp(*this); }
LogicalResult MulOp::verify() { return verifyOutOfPlaceBinOp(*this); }

LogicalResult AddInplaceOp::verify() { return verifyInplaceBinOp(*this); }
LogicalResult SubInplaceOp::verify() { return verifyInplaceBinOp(*this); }

LogicalResult AddConstInplaceOp::verify() { return verifyConstInplaceBinOp(*this); }
LogicalResult SubConstInplaceOp::verify() { return verifyConstInplaceBinOp(*this); }

LogicalResult ReleaseOp::verify() {
  if (static_cast<int64_t>(getReg()) < 0)
    return emitOpError("register index must be non-negative");
  return success();
}

LogicalResult ReturnOp::verify() {
  if (static_cast<int64_t>(getReg()) < 0)
    return emitOpError("register index must be non-negative");
  auto func = (*this)->getParentOfType<func::FuncOp>();
  FunctionType fty = func.getFunctionType();
  if (fty.getNumInputs() != 0 || fty.getNumResults() != 0)
    return emitOpError("enclosing function must have () -> () signature");
  return success();
}
