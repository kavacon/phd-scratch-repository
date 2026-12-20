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
  if (op.getDst() < 0 || op.getLhs() < 0 || op.getRhs() < 0)
    return op.emitOpError("register indices must be non-negative");
  if (op.getDst() == op.getLhs() || op.getDst() == op.getRhs())
    return op.emitOpError("dst register ") << op.getDst() << " must differ from lhs and rhs";
  return verifyQubitAllocation(op, op.getQubits(), op.getWidth());
}

template <typename Op>
LogicalResult verifyInplaceBinOp(Op op) {
  if (op.getAmount() < 0 || op.getTarget() < 0)
    return op.emitOpError("register indices must be non-negative");
  if (op.getTarget() == op.getAmount())
    return op.emitOpError("target and amount must be distinct registers, got ") << op.getTarget();
  return verifyWidth(op, op.getWidth());
}

template <typename Op>
LogicalResult verifyConstInplaceBinOp(Op op) {
  if (op.getTarget() < 0)
    return op.emitOpError("target register index must be non-negative");
  return verifyWidth(op, op.getWidth());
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
  if (getQubits() < 0)
    return emitOpError("pool qubits must be non-negative, got ") << getQubits();
  if (auto func = (*this)->getParentOfType<func::FuncOp>()) {
    int count = 0;
    func.walk([&](PoolOp) { ++count; });
    if (count > 1)
      return emitOpError("at most one vreg.pool op is allowed per function");
  }
  return success();
}

LogicalResult PrepConstOp::verify() {
  if (getReg() < 0)
    return emitOpError("register index must be non-negative");
  if (failed(verifyQubitAllocation(*this, getQubits(), getWidth())))
    return failure();
  if (!fitsSignedWidth(getValue(), getWidth()))
    return emitOpError("constant value ") << getValue() << " does not fit in signed width " << getWidth();
  return success();
}

LogicalResult PrepDistOp::verify() {
  if (getReg() < 0)
    return emitOpError("register index must be non-negative");
  if (getStart() >= getStop())
    return emitOpError("range requires start < stop, got ") << getStart() << ".." << getStop();
  if (failed(verifyQubitAllocation(*this, getQubits(), getWidth())))
    return failure();
  __int128 lo = static_cast<__int128>(getStart());
  __int128 hi = static_cast<__int128>(getStop()) - 1;
  if (!fitsSignedWidth(lo, getWidth()) || !fitsSignedWidth(hi, getWidth()))
    return emitOpError("range [") << getStart() << ", " << getStop() << ") does not fit in signed width " << getWidth();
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
  if (getReg() < 0)
    return emitOpError("register index must be non-negative");
  return success();
}

LogicalResult ReturnOp::verify() {
  if (getReg() < 0)
    return emitOpError("register index must be non-negative");
  auto func = (*this)->getParentOfType<func::FuncOp>();
  FunctionType fty = func.getFunctionType();
  if (fty.getNumInputs() != 0 || fty.getNumResults() != 0)
    return emitOpError("enclosing function must have () -> () signature");
  return success();
}
