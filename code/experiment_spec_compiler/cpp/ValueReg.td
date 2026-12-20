// Finite-width linear register (`vreg`) generic MLIR dialect for Stretch Goal S2.

include "mlir/IR/OpBase.td"
include "mlir/Interfaces/ControlFlowInterfaces.td"
include "mlir/Interfaces/SideEffectInterfaces.td"

def VReg_Dialect : Dialect {
  let name = "vreg";
  let cppNamespace = "::spec_compiler::vreg";
  let summary = "Finite-width linear register dialect with explicit qubit allocation and release";
}

//===----------------------------------------------------------------------===//
// Operations (Generic MLIR Form Only)
//===----------------------------------------------------------------------===//

class VReg_Op<string mnemonic, list<Trait> traits = []>
    : Op<VReg_Dialect, mnemonic, traits>;

def VReg_PoolOp : VReg_Op<"pool"> {
  let summary = "declare physical qubit pool size for the enclosing function";
  let arguments = (ins I64Attr:$qubits);
  let hasVerifier = 1;
}

def VReg_PrepConstOp : VReg_Op<"prep_const"> {
  let summary = "allocate and initialize a finite-width register to an integer constant";
  let arguments = (ins DenseI64ArrayAttr:$qubits,
                       I64Attr:$reg,
                       I64Attr:$value,
                       I64Attr:$width);
  let hasVerifier = 1;
}

def VReg_PrepDistOp : VReg_Op<"prep_dist"> {
  let summary = "allocate and prepare an independent integer range distribution register";
  let arguments = (ins DenseI64ArrayAttr:$qubits,
                       I64Attr:$reg,
                       I64Attr:$start,
                       I64Attr:$stop,
                       I64Attr:$width);
  let hasVerifier = 1;
}

class VReg_OutOfPlaceArithOp<string mnemonic> : VReg_Op<mnemonic> {
  let arguments = (ins I64Attr:$dst,
                       I64Attr:$lhs,
                       DenseI64ArrayAttr:$qubits,
                       I64Attr:$rhs,
                       I64Attr:$width);
  let hasVerifier = 1;
}

def VReg_AddOp : VReg_OutOfPlaceArithOp<"add"> {
  let summary = "allocate destination register and compute lhs + rhs";
}

def VReg_SubOp : VReg_OutOfPlaceArithOp<"sub"> {
  let summary = "allocate destination register and compute lhs - rhs";
}

def VReg_MulOp : VReg_OutOfPlaceArithOp<"mul"> {
  let summary = "allocate destination register and compute lhs * rhs";
}

class VReg_InplaceArithOp<string mnemonic> : VReg_Op<mnemonic> {
  let arguments = (ins I64Attr:$amount,
                       I64Attr:$target,
                       I64Attr:$width);
  let hasVerifier = 1;
}

def VReg_AddInplaceOp : VReg_InplaceArithOp<"add_inplace"> {
  let summary = "update target register in place by adding amount register";
}

def VReg_SubInplaceOp : VReg_InplaceArithOp<"sub_inplace"> {
  let summary = "update target register in place by subtracting amount register";
}

class VReg_ConstInplaceArithOp<string mnemonic> : VReg_Op<mnemonic> {
  let arguments = (ins I64Attr:$amount,
                       I64Attr:$target,
                       I64Attr:$width);
  let hasVerifier = 1;
}

def VReg_AddConstInplaceOp : VReg_ConstInplaceArithOp<"add_const_inplace"> {
  let summary = "update target register in place by adding an integer constant";
}

def VReg_SubConstInplaceOp : VReg_ConstInplaceArithOp<"sub_const_inplace"> {
  let summary = "update target register in place by subtracting an integer constant";
}

def VReg_ReleaseOp : VReg_Op<"release"> {
  let summary = "reversibly uncompute and release a register back to |0>";
  let arguments = (ins I64Attr:$reg);
  let hasVerifier = 1;
}

def VReg_ReturnOp : VReg_Op<"return", [Pure, HasParent<"::mlir::func::FuncOp">, ReturnLike, Terminator]> {
  let summary = "return a register from a function";
  let arguments = (ins I64Attr:$reg);
  let hasVerifier = 1;
}
