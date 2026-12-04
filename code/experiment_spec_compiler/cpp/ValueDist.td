// Stripped-back Value-dist (`vdist`) MLIR dialect derived strictly from Syntax.thy / BigStep.thy.

include "mlir/IR/OpBase.td"
include "mlir/IR/AttrTypeBase.td"
include "mlir/IR/BuiltinTypeInterfaces.td"
include "mlir/Interfaces/ControlFlowInterfaces.td"
include "mlir/Interfaces/SideEffectInterfaces.td"

def VDist_Dialect : Dialect {
  let name = "vdist";
  let cppNamespace = "::spec_compiler::vdist";
  let summary = "Value-distribution dialect for Syntax.thy big-step RV semantics";
  let useDefaultTypePrinterParser = 1;
  let useDefaultAttributePrinterParser = 1;
  let hasConstantMaterializer = 1;
}

//===----------------------------------------------------------------------===//
// Types
//===----------------------------------------------------------------------===//

def VDist_RealType : TypeDef<VDist_Dialect, "Real", [MemRefElementTypeInterface]> {
  let summary = "exact unbounded mathematical real with value-local failure";
  let mnemonic = "real";
}

def VDist_DistType : TypeDef<VDist_Dialect, "Dist", [MemRefElementTypeInterface]> {
  let summary = "random variable over real_err";
  let mnemonic = "dist";
  let parameters = (ins "::mlir::Type":$element);
  let assemblyFormat = "`<` $element `>`";
  let genVerifyDecl = 1;
}

def VDist_VecType : TypeDef<VDist_Dialect, "Vec", [MemRefElementTypeInterface]> {
  let summary = "non-empty heterogeneous vector of scalar value-dist types";
  let mnemonic = "vec";
  let parameters = (ins ArrayRefParameter<"::mlir::Type", "element types">:$elements);
  let assemblyFormat = "`<` $elements `>`";
  let genVerifyDecl = 1;
}

def VDist_Real : DialectType<VDist_Dialect,
    CPred<"::llvm::isa<::spec_compiler::vdist::RealType>($_self)">,
    "exact real">;
def VDist_Dist : DialectType<VDist_Dialect,
    CPred<"::llvm::isa<::spec_compiler::vdist::DistType>($_self)">,
    "real distribution">;
def VDist_Vec : DialectType<VDist_Dialect,
    CPred<"::llvm::isa<::spec_compiler::vdist::VecType>($_self)">,
    "value-dist vector">;
def VDist_Scalar : AnyTypeOf<[VDist_Real, VDist_Dist], "scalar value-dist type">;
def VDist_Any : AnyTypeOf<[VDist_Real, VDist_Dist, VDist_Vec], "any value-dist type">;

//===----------------------------------------------------------------------===//
// Attributes
//===----------------------------------------------------------------------===//

def VDist_RatAttr : AttrDef<VDist_Dialect, "Rat", []> {
  let summary = "exact reduced rational number num/den with den > 0";
  let mnemonic = "rat";
  let parameters = (ins "int64_t":$num, "int64_t":$den);
  let assemblyFormat = "`<` $num `,` $den `>`";
  let genVerifyDecl = 1;
}

//===----------------------------------------------------------------------===//
// Operations
//===----------------------------------------------------------------------===//

class VDist_Op<string mnemonic, list<Trait> traits = []>
    : Op<VDist_Dialect, mnemonic, traits>;

def VDist_ConstOp : VDist_Op<"const", [Pure, ConstantLike]> {
  let summary = "exact rational constant";
  let arguments = (ins VDist_RatAttr:$value);
  let results = (outs VDist_Real:$result);
  let hasCustomAssemblyFormat = 1;
  let hasFolder = 1;
}

def VDist_DistOp : VDist_Op<"dist"> {
  let summary = "fresh independent real probability law instance";
  let arguments = (ins StrAttr:$law);
  let results = (outs Res<VDist_Dist, "independent random variable", [MemAlloc]>:$result);
  let assemblyFormat = "$law attr-dict `:` type($result)";
}

class VDist_ArithOp<string mnemonic> : VDist_Op<mnemonic, [Pure]> {
  let arguments = (ins VDist_Any:$lhs, VDist_Any:$rhs);
  let results = (outs VDist_Any:$result);
  let assemblyFormat = "$lhs `,` $rhs attr-dict `:` type($lhs) `,` type($rhs) `->` type($result)";
  let hasVerifier = 1;
  let hasFolder = 1;
}

def VDist_AddOp : VDist_ArithOp<"add"> {
  let summary = "strict scalar or elementwise vector addition";
}

def VDist_SubOp : VDist_ArithOp<"sub"> {
  let summary = "strict scalar or elementwise vector subtraction";
}

def VDist_MulOp : VDist_ArithOp<"mul"> {
  let summary = "strict scalar or scalar-vector multiplication";
}

def VDist_DivOp : VDist_ArithOp<"div"> {
  let summary = "strict scalar or vector-by-scalar division";
}

def VDist_DotOp : VDist_Op<"dot", [Pure]> {
  let summary = "strict inner product of two equal-length vectors";
  let arguments = (ins VDist_Vec:$lhs, VDist_Vec:$rhs);
  let results = (outs VDist_Scalar:$result);
  let assemblyFormat = "$lhs `,` $rhs attr-dict `:` type($lhs) `,` type($rhs) `->` type($result)";
  let hasVerifier = 1;
}

def VDist_VecOp : VDist_Op<"vec", [Pure]> {
  let summary = "construct a non-empty heterogeneous vector from scalar values";
  let arguments = (ins Variadic<VDist_Scalar>:$elements);
  let results = (outs VDist_Vec:$result);
  let assemblyFormat = "`(` $elements `)` attr-dict `:` `(` type($elements) `)` `->` type($result)";
  let hasVerifier = 1;
}

def VDist_ExtractOp : VDist_Op<"extract", [Pure]> {
  let summary = "extract a scalar component from a vector";
  let arguments = (ins VDist_Vec:$vec, I64Attr:$index);
  let results = (outs VDist_Scalar:$result);
  let assemblyFormat = "$vec `[` $index `]` attr-dict `:` type($vec) `->` type($result)";
  let hasVerifier = 1;
}

def VDist_InstanceOp : VDist_Op<"instance"> {
  let summary = "independent re-prepared instance of a computed random variable";
  let arguments = (ins VDist_Dist:$input);
  let results = (outs Res<VDist_Dist, "independent re-prepared random variable", [MemAlloc]>:$result);
  let assemblyFormat = "$input attr-dict `:` type($input) `->` type($result)";
}

def VDist_ReturnOp : VDist_Op<"return", [Pure, HasParent<"::mlir::func::FuncOp">, ReturnLike, Terminator]> {
  let summary = "return a scalar value from a function";
  let arguments = (ins VDist_Scalar:$value);
  let assemblyFormat = "$value attr-dict `:` type($value)";
  let hasVerifier = 1;
}
