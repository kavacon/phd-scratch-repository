"""Thin xDSL-based S-expression bridge to ``spec-validator``."""

from __future__ import annotations

from dataclasses import dataclass
import os
from pathlib import Path
import subprocess

from xdsl.context import Context
from xdsl.dialects.builtin import ArrayAttr, Builtin, IntAttr, IntegerAttr, StringAttr, i64
from xdsl.dialects.func import Func, FuncOp
from xdsl.dialects.memref import AllocaOp, LoadOp, MemRef, StoreOp
from xdsl.ir import Attribute, Dialect, ParametrizedAttribute, SSAValue, TypeAttribute
from xdsl.irdl import (
    IRDLOperation,
    irdl_attr_definition,
    irdl_op_definition,
    operand_def,
    prop_def,
    result_def,
    traits_def,
    var_operand_def,
)
from xdsl.parser import AttrParser, Parser
from xdsl.traits import IsTerminator

from experiment_spec_compiler.elaborate import (
    EDist,
    EDistIndep,
    EOp,
    EReal,
    EVar,
    EVec,
    Expr,
    Prog,
    SAssign,
    SExpr,
    SUpdate,
    Stmt,
    parse,
)


@dataclass(frozen=True)
class CertificationResult:
    certified: bool
    message: str
    sexpr: str | None = None


@irdl_attr_definition
class RealType(ParametrizedAttribute, TypeAttribute):
    name = "vdist.real"


@irdl_attr_definition
class DistType(ParametrizedAttribute, TypeAttribute):
    name = "vdist.dist"
    element: Attribute


@irdl_attr_definition
class VecType(ParametrizedAttribute, TypeAttribute):
    name = "vdist.vec"
    elements: ArrayAttr[Attribute]

    @classmethod
    def parse_parameters(cls, parser: AttrParser):
        elems = parser.parse_comma_separated_list(AttrParser.Delimiter.ANGLE, parser.parse_type)
        return (ArrayAttr(elems),)


@irdl_attr_definition
class RatAttr(ParametrizedAttribute):
    name = "vdist.rat"
    num: IntAttr
    den: IntAttr

    @classmethod
    def parse_parameters(cls, parser: AttrParser):
        parser.parse_characters("<")
        num = parser.parse_integer(allow_boolean=False)
        parser.parse_characters(",")
        den = parser.parse_integer(allow_boolean=False)
        parser.parse_characters(">")
        return IntAttr(num), IntAttr(den)


@irdl_op_definition
class ConstOp(IRDLOperation):
    name = "vdist.const"
    value = prop_def(RatAttr)
    result = result_def(RealType)

    @classmethod
    def parse(cls, parser: Parser):
        val = parser.parse_attribute()
        attrs = parser.parse_optional_attr_dict()
        parser.parse_characters(":")
        res_ty = parser.parse_type()
        return cls.build(result_types=[res_ty], properties={"value": val}, attributes=attrs)


@irdl_op_definition
class DistOp(IRDLOperation):
    name = "vdist.dist"
    law = prop_def(StringAttr)
    result = result_def(DistType)
    assembly_format = "$law attr-dict `:` type($result)"


class _BinOp(IRDLOperation):
    lhs = operand_def()
    rhs = operand_def()
    result = result_def()
    assembly_format = "$lhs `,` $rhs attr-dict `:` type($lhs) `,` type($rhs) `->` type($result)"


@irdl_op_definition
class AddOp(_BinOp):
    name = "vdist.add"


@irdl_op_definition
class SubOp(_BinOp):
    name = "vdist.sub"


@irdl_op_definition
class MulOp(_BinOp):
    name = "vdist.mul"


@irdl_op_definition
class DivOp(_BinOp):
    name = "vdist.div"


@irdl_op_definition
class DotOp(_BinOp):
    name = "vdist.dot"


@irdl_op_definition
class VecOp(IRDLOperation):
    name = "vdist.vec"
    elements = var_operand_def()
    result = result_def(VecType)
    assembly_format = "`(` $elements `)` attr-dict `:` `(` type($elements) `)` `->` type($result)"


@irdl_op_definition
class ExtractOp(IRDLOperation):
    name = "vdist.extract"
    vec = operand_def(VecType)
    index = prop_def(IntegerAttr)
    result = result_def()

    @classmethod
    def parse(cls, parser: Parser):
        vec = parser.parse_unresolved_operand()
        parser.parse_characters("[")
        idx = parser.parse_integer(allow_boolean=False)
        parser.parse_characters("]")
        attrs = parser.parse_optional_attr_dict()
        parser.parse_characters(":")
        vec_ty = parser.parse_type()
        parser.parse_characters("->")
        res_ty = parser.parse_type()
        return cls.build(
            operands=[parser.resolve_operand(vec, vec_ty)],
            result_types=[res_ty],
            properties={"index": IntegerAttr(idx, i64)},
            attributes=attrs,
        )


@irdl_op_definition
class InstanceOp(IRDLOperation):
    name = "vdist.instance"
    input = operand_def(DistType)
    result = result_def(DistType)
    assembly_format = "$input attr-dict `:` type($input) `->` type($result)"


@irdl_op_definition
class ReturnOp(IRDLOperation):
    name = "vdist.return"
    value = operand_def()
    traits = traits_def(IsTerminator())
    assembly_format = "$value attr-dict `:` type($value)"


_VDIST = Dialect(
    "vdist",
    [ConstOp, DistOp, AddOp, SubOp, MulOp, DivOp, DotOp, VecOp, ExtractOp, InstanceOp, ReturnOp],
    [RealType, DistType, VecType, RatAttr],
)
_CTX = Context()
for _dialect in (Builtin, Func, MemRef, _VDIST):
    _CTX.load_dialect(_dialect)


def _q(text: str) -> str:
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


def _ty_sexpr(ty: Attribute) -> str:
    if isinstance(ty, RealType):
        return "real"
    if isinstance(ty, DistType):
        return "dist"
    if isinstance(ty, VecType):
        return f"(vec ({' '.join(_ty_sexpr(t) for t in ty.elements.data)}))"
    raise ValueError(f"unsupported vdist type: {ty}")


def _expr_sexpr(expr: Expr) -> str:
    if isinstance(expr, EReal):
        return f"(real (rat {expr.value.numerator} {expr.value.denominator}))"
    if isinstance(expr, EVar):
        return f"(var {_q(expr.name)})"
    if isinstance(expr, EDist):
        return f"(dist {_q(expr.law)})"
    if isinstance(expr, EDistIndep):
        return f"(indep {_expr_sexpr(expr.expr)})"
    if isinstance(expr, EOp):
        return f"(op {expr.op} {_expr_sexpr(expr.lhs)} {_expr_sexpr(expr.rhs)})"
    if isinstance(expr, EVec):
        return f"(vec ({' '.join(_expr_sexpr(e) for e in expr.elements)}))"
    raise TypeError(f"unexpected AST expr: {expr!r}")


def _stmt_sexpr(stmt: Stmt) -> str:
    if isinstance(stmt, SAssign):
        return f"(assign {_q(stmt.name)} {_expr_sexpr(stmt.expr)})"
    if isinstance(stmt, SUpdate):
        return f"(update {_q(stmt.name)} {stmt.op} {_expr_sexpr(stmt.expr)})"
    if isinstance(stmt, SExpr):
        return f"(expr {_expr_sexpr(stmt.expr)})"
    raise TypeError(f"unexpected AST stmt: {stmt!r}")


def _ir_sexpr(mlir_text: str) -> str:
    module = Parser(_CTX, mlir_text).parse_module()
    fn = next((op for op in module.ops if isinstance(op, FuncOp) and op.sym_name.data == "main"), None)
    if fn is None:
        raise ValueError("MLIR module contains no func.func @main")
    if len(fn.body.blocks) != 1:
        raise ValueError("expected single-block func.func @main")
    names: dict[SSAValue, str] = {}
    ssa = lambda v: names.setdefault(v, f"v{len(names)}")
    ops: list[str] = []
    ret: str | None = None
    for op in fn.body.block.ops:
        if ret is not None:
            raise ValueError("unexpected operation after vdist.return")
        if isinstance(op, AllocaOp):
            ops.append(f"(alloca {_q(ssa(op.results[0]))} {_ty_sexpr(op.results[0].type.element_type)})")
        elif isinstance(op, StoreOp):
            ops.append(f"(store {_q(ssa(op.value))} {_q(ssa(op.memref))})")
        elif isinstance(op, LoadOp):
            ops.append(f"(load {_q(ssa(op.results[0]))} {_q(ssa(op.memref))} {_ty_sexpr(op.results[0].type)})")
        elif isinstance(op, ConstOp):
            ops.append(f"(const {_q(ssa(op.result))} (rat {op.value.num.data} {op.value.den.data}))")
        elif isinstance(op, DistOp):
            ops.append(f"(dist {_q(ssa(op.result))} {_q(op.law.data)})")
        elif isinstance(op, (AddOp, SubOp, MulOp, DivOp)):
            tag = op.name.split(".", 1)[1]
            ops.append(f"(op {_q(ssa(op.result))} {tag} {_q(ssa(op.lhs))} {_q(ssa(op.rhs))} {_ty_sexpr(op.result.type)})")
        elif isinstance(op, DotOp):
            ops.append(f"(dot {_q(ssa(op.result))} {_q(ssa(op.lhs))} {_q(ssa(op.rhs))} {_ty_sexpr(op.result.type)})")
        elif isinstance(op, VecOp):
            elems = " ".join(_q(ssa(v)) for v in op.elements)
            ops.append(f"(vec {_q(ssa(op.result))} ({elems}) {_ty_sexpr(op.result.type)})")
        elif isinstance(op, ExtractOp):
            ops.append(f"(extract {_q(ssa(op.result))} {_q(ssa(op.vec))} {op.index.value.data} {_ty_sexpr(op.result.type)})")
        elif isinstance(op, InstanceOp):
            ops.append(f"(instance {_q(ssa(op.result))} {_q(ssa(op.input))})")
        elif isinstance(op, ReturnOp):
            ret = f"(return {_q(ssa(op.value))} {_ty_sexpr(op.value.type)})"
        else:
            raise ValueError(f"unsupported IR operation: {op.name}")
    if ret is None:
        raise ValueError("MLIR func.func missing vdist.return")
    return f"(ir ({' '.join(ops)}) {ret})"


def to_sexpr(prog: Prog | str, mlir_pre: str, mlir_post: str) -> str:
    """Serialise ``(AST, MLIR_pre, MLIR_post)`` into canonical ``(certify ...)`` S-expr."""
    ast = parse(prog) if isinstance(prog, str) else prog
    ast_sexpr = f"(prog ({' '.join(_stmt_sexpr(s) for s in ast.stmts)}) {_expr_sexpr(ast.ret)})"
    return f"(certify {ast_sexpr} {_ir_sexpr(mlir_pre)} {_ir_sexpr(mlir_post)})"


def find_validator_binary() -> Path:
    """Locate the compiled Isabelle/PolyML ``spec-validator`` binary."""
    env_bin = os.environ.get("SPEC_VALIDATOR")
    if env_bin:
        candidate = Path(env_bin)
        if candidate.is_file():
            return candidate
        raise FileNotFoundError(f"SPEC_VALIDATOR does not exist: {candidate}")
    candidate = Path(__file__).resolve().parents[3] / "build" / "experiment_spec_compiler" / "spec-validator"
    if candidate.is_file():
        return candidate
    raise FileNotFoundError(f"spec-validator not found at {candidate}")


def certify(
    prog: Prog | str,
    mlir_pre: str,
    mlir_post: str,
    *,
    validator_bin: Path | None = None,
) -> CertificationResult:
    """Certify ``(prog, mlir_pre, mlir_post)`` via ``spec-validator``."""
    sexpr = to_sexpr(prog, mlir_pre, mlir_post)
    binary = validator_bin or find_validator_binary()
    proc = subprocess.run([str(binary)], input=sexpr, text=True, capture_output=True, check=False)
    output = (proc.stdout or proc.stderr).strip()
    if proc.returncode == 0:
        return CertificationResult(certified=True, message=output or "CERTIFIED", sexpr=sexpr)
    if proc.returncode == 1:
        return CertificationResult(certified=False, message=output or "REJECTED", sexpr=sexpr)
    raise RuntimeError(f"spec-validator error ({proc.returncode}): {output}")
