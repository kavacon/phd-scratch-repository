#include "Dialects.h"
#include "mlir/IR/PatternMatch.h"
#include "mlir/Transforms/InliningUtils.h"
#include "llvm/ADT/TypeSwitch.h"
#include <cstdint>
#include <limits>
#include <numeric>
#include <optional>

using namespace mlir;
using namespace spec_compiler::vdist;

#include "ValueDistDialect.cpp.inc"
#define GET_TYPEDEF_CLASSES
#include "ValueDistTypes.cpp.inc"
#define GET_ATTRDEF_CLASSES
#include "ValueDistAttrs.cpp.inc"
#define GET_OP_CLASSES
#include "ValueDistOps.cpp.inc"

namespace {
struct VDistInlinerInterface : DialectInlinerInterface {
  using DialectInlinerInterface::DialectInlinerInterface;
  bool isLegalToInline(Operation *, Region *, bool, IRMapping &) const final { return true; }
  bool isLegalToInline(Region *, Region *, bool, IRMapping &) const final { return true; }
};

bool isScalarType(Type t) { return isa<RealType, DistType>(t); }

Type scalarJoin(Type a, Type b) {
  if (isa<RealType>(a) && isa<RealType>(b))
    return a;
  return DistType::get(a.getContext(), RealType::get(a.getContext()));
}

std::optional<Type> expectedBinaryType(StringRef opName, Type lhs, Type rhs) {
  MLIRContext *ctx = lhs.getContext();
  if (isScalarType(lhs) && isScalarType(rhs))
    return scalarJoin(lhs, rhs);

  auto lhsVec = dyn_cast<VecType>(lhs);
  auto rhsVec = dyn_cast<VecType>(rhs);
  if ((opName == "add" || opName == "sub") && lhsVec && rhsVec) {
    ArrayRef<Type> as = lhsVec.getElements();
    ArrayRef<Type> bs = rhsVec.getElements();
    if (as.empty() || as.size() != bs.size())
      return std::nullopt;
    SmallVector<Type> out;
    out.reserve(as.size());
    for (auto [a, b] : llvm::zip(as, bs))
      out.push_back(scalarJoin(a, b));
    return VecType::get(ctx, out);
  }

  if (opName == "mul" && lhsVec && isScalarType(rhs)) {
    SmallVector<Type> out;
    for (Type a : lhsVec.getElements())
      out.push_back(scalarJoin(a, rhs));
    return VecType::get(ctx, out);
  }

  if (opName == "mul" && isScalarType(lhs) && rhsVec) {
    SmallVector<Type> out;
    for (Type b : rhsVec.getElements())
      out.push_back(scalarJoin(lhs, b));
    return VecType::get(ctx, out);
  }

  if (opName == "div" && lhsVec && isScalarType(rhs)) {
    SmallVector<Type> out;
    for (Type a : lhsVec.getElements())
      out.push_back(scalarJoin(a, rhs));
    return VecType::get(ctx, out);
  }

  return std::nullopt;
}

template <typename Op>
LogicalResult verifyArithOp(Op op, StringRef opName) {
  std::optional<Type> expected = expectedBinaryType(opName, op.getLhs().getType(), op.getRhs().getType());
  if (!expected)
    return op.emitOpError("invalid operand types for vdist.") << opName;
  if (op.getResult().getType() != *expected)
    return op.emitOpError("result type ") << op.getResult().getType() << " does not match expected " << *expected;
  return success();
}

std::optional<RatAttr> makeReducedRat(MLIRContext *ctx, __int128 num, __int128 den) {
  if (den == 0)
    return std::nullopt;
  if (den < 0) {
    num = -num;
    den = -den;
  }
  if (num == 0)
    return RatAttr::get(ctx, 0, 1);

  unsigned __int128 absNum = num < 0 ? static_cast<unsigned __int128>(-num) : static_cast<unsigned __int128>(num);
  unsigned __int128 absDen = static_cast<unsigned __int128>(den);
  while (absDen != 0) {
    unsigned __int128 rem = absNum % absDen;
    absNum = absDen;
    absDen = rem;
  }
  __int128 g = static_cast<__int128>(absNum);
  num /= g;
  den /= g;

  if (num < std::numeric_limits<int64_t>::min() || num > std::numeric_limits<int64_t>::max() ||
      den < 1 || den > std::numeric_limits<int64_t>::max())
    return std::nullopt;

  return RatAttr::get(ctx, static_cast<int64_t>(num), static_cast<int64_t>(den));
}
} // namespace

void VDistDialect::initialize() {
  addTypes<
#define GET_TYPEDEF_LIST
#include "ValueDistTypes.cpp.inc"
      >();
  addAttributes<
#define GET_ATTRDEF_LIST
#include "ValueDistAttrs.cpp.inc"
      >();
  addOperations<
#define GET_OP_LIST
#include "ValueDistOps.cpp.inc"
      >();
  addInterfaces<VDistInlinerInterface>();
}

Operation *VDistDialect::materializeConstant(OpBuilder &builder, Attribute value, Type type, Location loc) {
  if (auto rat = dyn_cast<RatAttr>(value)) {
    if (isa<RealType>(type))
      return builder.create<ConstOp>(loc, type, rat);
  }
  return nullptr;
}

//===----------------------------------------------------------------------===//
// Types & Attributes Verifiers
//===----------------------------------------------------------------------===//

LogicalResult DistType::verify(function_ref<InFlightDiagnostic()> emitError, Type element) {
  if (!llvm::isa<RealType>(element))
    return emitError() << "vdist.dist element type must be !vdist.real, got " << element;
  return success();
}

LogicalResult VecType::verify(function_ref<InFlightDiagnostic()> emitError, ArrayRef<Type> elements) {
  if (elements.empty())
    return emitError() << "vdist.vec must be non-empty";
  for (Type elem : elements) {
    if (!isScalarType(elem))
      return emitError() << "vdist.vec element must be !vdist.real or !vdist.dist<!vdist.real>, got " << elem;
  }
  return success();
}

LogicalResult RatAttr::verify(function_ref<InFlightDiagnostic()> emitError, int64_t num, int64_t den) {
  if (den <= 0)
    return emitError() << "vdist.rat denominator must be positive, got " << den;
  if (num == 0 && den != 1)
    return emitError() << "vdist.rat zero must be normalized as <0, 1>, got <0, " << den << ">";
  uint64_t absNum = num < 0 ? uint64_t(-(num + 1)) + 1 : uint64_t(num);
  if (std::gcd(absNum, static_cast<uint64_t>(den)) != 1)
    return emitError() << "vdist.rat <" << num << ", " << den << "> must be in lowest terms";
  return success();
}

//===----------------------------------------------------------------------===//
// Operation Verifiers & Folders
//===----------------------------------------------------------------------===//

OpFoldResult ConstOp::fold(FoldAdaptor adaptor) { return getValue(); }

ParseResult ConstOp::parse(OpAsmParser &parser, OperationState &result) {
  auto realTy = RealType::get(parser.getContext());
  RatAttr valueAttr;
  if (parser.parseAttribute(valueAttr, realTy, "value", result.attributes))
    return failure();
  if (parser.parseOptionalAttrDict(result.attributes))
    return failure();
  Type resultType = realTy;
  if (succeeded(parser.parseOptionalColon())) {
    if (parser.parseType(resultType))
      return failure();
  }
  result.addTypes(resultType);
  return success();
}

void ConstOp::print(OpAsmPrinter &p) {
  p << " " << getValue();
  p.printOptionalAttrDict((*this)->getAttrs(), {getValueAttrName()});
  p << " : " << getType();
}

LogicalResult AddOp::verify() { return verifyArithOp(*this, "add"); }
LogicalResult SubOp::verify() { return verifyArithOp(*this, "sub"); }
LogicalResult MulOp::verify() { return verifyArithOp(*this, "mul"); }
LogicalResult DivOp::verify() { return verifyArithOp(*this, "div"); }

OpFoldResult AddOp::fold(FoldAdaptor adaptor) {
  auto lhs = dyn_cast_or_null<RatAttr>(adaptor.getLhs());
  auto rhs = dyn_cast_or_null<RatAttr>(adaptor.getRhs());
  if (!lhs || !rhs)
    return {};
  __int128 num = static_cast<__int128>(lhs.getNum()) * rhs.getDen() +
                 static_cast<__int128>(rhs.getNum()) * lhs.getDen();
  __int128 den = static_cast<__int128>(lhs.getDen()) * rhs.getDen();
  if (auto folded = makeReducedRat(getContext(), num, den))
    return *folded;
  return {};
}

OpFoldResult SubOp::fold(FoldAdaptor adaptor) {
  auto lhs = dyn_cast_or_null<RatAttr>(adaptor.getLhs());
  auto rhs = dyn_cast_or_null<RatAttr>(adaptor.getRhs());
  if (!lhs || !rhs)
    return {};
  __int128 num = static_cast<__int128>(lhs.getNum()) * rhs.getDen() -
                 static_cast<__int128>(rhs.getNum()) * lhs.getDen();
  __int128 den = static_cast<__int128>(lhs.getDen()) * rhs.getDen();
  if (auto folded = makeReducedRat(getContext(), num, den))
    return *folded;
  return {};
}

OpFoldResult MulOp::fold(FoldAdaptor adaptor) {
  auto lhs = dyn_cast_or_null<RatAttr>(adaptor.getLhs());
  auto rhs = dyn_cast_or_null<RatAttr>(adaptor.getRhs());
  if (!lhs || !rhs)
    return {};
  __int128 num = static_cast<__int128>(lhs.getNum()) * rhs.getNum();
  __int128 den = static_cast<__int128>(lhs.getDen()) * rhs.getDen();
  if (auto folded = makeReducedRat(getContext(), num, den))
    return *folded;
  return {};
}

OpFoldResult DivOp::fold(FoldAdaptor adaptor) {
  auto lhs = dyn_cast_or_null<RatAttr>(adaptor.getLhs());
  auto rhs = dyn_cast_or_null<RatAttr>(adaptor.getRhs());
  if (!lhs || !rhs || rhs.getNum() == 0)
    return {};
  __int128 num = static_cast<__int128>(lhs.getNum()) * rhs.getDen();
  __int128 den = static_cast<__int128>(lhs.getDen()) * rhs.getNum();
  if (auto folded = makeReducedRat(getContext(), num, den))
    return *folded;
  return {};
}

LogicalResult DotOp::verify() {
  auto lhsVec = cast<VecType>(getLhs().getType());
  auto rhsVec = cast<VecType>(getRhs().getType());
  if (lhsVec.getElements().size() != rhsVec.getElements().size())
    return emitOpError("dot operands must have the same length");
  Type expected = RealType::get(getContext());
  for (auto [a, b] : llvm::zip(lhsVec.getElements(), rhsVec.getElements()))
    expected = scalarJoin(expected, scalarJoin(a, b));
  if (getResult().getType() != expected)
    return emitOpError("result type ") << getResult().getType() << " does not match expected " << expected;
  return success();
}

LogicalResult VecOp::verify() {
  if (getElements().empty())
    return emitOpError("vdist.vec must have at least one element");
  auto vecType = cast<VecType>(getResult().getType());
  if (vecType.getElements().size() != getElements().size())
    return emitOpError("result vector length does not match operand count");
  for (auto [operand, elemType] : llvm::zip(getElements(), vecType.getElements())) {
    if (operand.getType() != elemType)
      return emitOpError("operand type ") << operand.getType() << " does not match vector element type " << elemType;
  }
  return success();
}

LogicalResult ExtractOp::verify() {
  auto vecType = cast<VecType>(getVec().getType());
  int64_t idx = getIndex();
  if (idx < 0 || static_cast<size_t>(idx) >= vecType.getElements().size())
    return emitOpError("index ") << idx << " out of bounds for vector of length " << vecType.getElements().size();
  Type expected = vecType.getElements()[static_cast<size_t>(idx)];
  if (getResult().getType() != expected)
    return emitOpError("result type ") << getResult().getType() << " does not match element type " << expected;
  return success();
}

LogicalResult ReturnOp::verify() {
  auto func = (*this)->getParentOfType<func::FuncOp>();
  ArrayRef<Type> resTypes = func.getFunctionType().getResults();
  if (resTypes.size() != 1 || resTypes[0] != getValue().getType())
    return emitOpError("operand type ") << getValue().getType() << " must match enclosing function result type";
  return success();
}
