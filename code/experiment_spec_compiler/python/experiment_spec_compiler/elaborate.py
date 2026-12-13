"""Exact ``Syntax.thy`` parser, ``Types.thy`` typechecker, and ``MLIR_pre`` elaborator."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
import re
from typing import Literal, Union

from lark import Lark, Transformer, v_args
from lark.exceptions import LarkError

BinOp = Literal["add", "sub", "mul", "div"]


class ParseError(ValueError):
    """Raised when source text violates the ``Syntax.thy`` grammar."""


class ElaborationError(ValueError):
    """Raised when a parsed program fails ``Types.thy`` static typing."""


# ---------------------------------------------------------------------------
# AST (1-to-1 with Syntax.thy)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class EReal:
    value: Fraction


@dataclass(frozen=True)
class EVar:
    name: str


@dataclass(frozen=True)
class EDist:
    law: str


@dataclass(frozen=True)
class EDistIndep:
    expr: Expr


@dataclass(frozen=True)
class EOp:
    op: BinOp
    lhs: Expr
    rhs: Expr


@dataclass(frozen=True)
class EVec:
    elements: tuple[Expr, ...]


Expr = Union[EReal, EVar, EDist, EDistIndep, EOp, EVec]


@dataclass(frozen=True)
class SAssign:
    name: str
    expr: Expr


@dataclass(frozen=True)
class SUpdate:
    name: str
    op: BinOp
    expr: Expr


@dataclass(frozen=True)
class SExpr:
    expr: Expr


Stmt = Union[SAssign, SUpdate, SExpr]


@dataclass(frozen=True)
class Prog:
    stmts: tuple[Stmt, ...]
    ret: Expr


# ---------------------------------------------------------------------------
# Static Types (1-to-1 with Types.thy)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ScalarTy:
    kind: Literal["real", "dist"]

    @property
    def mlir(self) -> str:
        return "!vdist.real" if self.kind == "real" else "!vdist.dist<!vdist.real>"


@dataclass(frozen=True)
class VecTy:
    elements: tuple[ScalarTy, ...]

    @property
    def mlir(self) -> str:
        inner = ", ".join(elem.mlir for elem in self.elements)
        return f"!vdist.vec<{inner}>"


Ty = Union[ScalarTy, VecTy]

REAL = ScalarTy("real")
DIST = ScalarTy("dist")


def scalar_join(a: ScalarTy, b: ScalarTy) -> ScalarTy:
    return REAL if (a == REAL and b == REAL) else DIST


def type_of_op(op: BinOp, lhs: Ty, rhs: Ty) -> Ty:
    if isinstance(lhs, ScalarTy) and isinstance(rhs, ScalarTy):
        return scalar_join(lhs, rhs)
    if isinstance(lhs, VecTy) and isinstance(rhs, VecTy):
        if len(lhs.elements) == 0 or len(lhs.elements) != len(rhs.elements):
            raise ElaborationError(f"vector length mismatch for '{op}': {lhs.mlir} vs {rhs.mlir}")
        if op in ("add", "sub"):
            return VecTy(tuple(scalar_join(a, b) for a, b in zip(lhs.elements, rhs.elements)))
        if op == "mul":
            res = REAL
            for a, b in zip(lhs.elements, rhs.elements):
                res = scalar_join(res, scalar_join(a, b))
            return res
        raise ElaborationError(f"unsupported vector-vector operator '{op}'")
    if isinstance(lhs, VecTy) and isinstance(rhs, ScalarTy) and op in ("mul", "div"):
        return VecTy(tuple(scalar_join(a, rhs) for a in lhs.elements))
    if isinstance(lhs, ScalarTy) and isinstance(rhs, VecTy) and op == "mul":
        return VecTy(tuple(scalar_join(lhs, b) for b in rhs.elements))
    raise ElaborationError(f"type mismatch for '{op}': {lhs.mlir} and {rhs.mlir}")


# ---------------------------------------------------------------------------
# Local Lark v3 Parser -> Syntax.thy AST
# ---------------------------------------------------------------------------

_GRAMMAR_PATH = (
    Path(__file__).resolve().parents[3] / "helper" / "resources" / "grammar_v3.lark"
)
_PARSER: Lark | None = None


def _get_parser() -> Lark:
    global _PARSER
    if _PARSER is None:
        _PARSER = Lark(_GRAMMAR_PATH.read_text(encoding="utf-8"), parser="lalr", start="start")
    return _PARSER


def _binary(op: BinOp):
    def build(_self, lhs: Expr, rhs: Expr) -> EOp:
        return EOp(op, lhs, rhs)

    return build


def _update(op: BinOp):
    def build(_self, name, expr: Expr) -> SUpdate:
        return SUpdate(str(name), op, expr)

    return build


@v_args(inline=True)
class _ToSyntax(Transformer):
    """Lark parse tree (``grammar_v3.lark``) -> exact ``Syntax.thy`` AST."""

    add, sub, mul, div = _binary("add"), _binary("sub"), _binary("mul"), _binary("div")
    add_update = _update("add")
    sub_update = _update("sub")
    mul_update = _update("mul")
    div_update = _update("div")

    def start(self, *items) -> Prog:
        return Prog(tuple(items[:-1]), items[-1])

    def assignment(self, name, expr: Expr) -> SAssign:
        return SAssign(str(name), expr)

    def expr_statement(self, expr: Expr) -> SExpr:
        return SExpr(expr)

    def return_stmt(self, expr: Expr) -> Expr:
        return expr

    def pos_number(self, text) -> EReal:
        return EReal(Fraction(str(text)))

    def neg_number(self, text) -> EReal:
        return EReal(-Fraction(str(text)))

    def distribution(self, text) -> EDist:
        match = re.fullmatch(r"(-?\d+)\s*\.\.\s*(-?\d+)", str(text))
        if match is None:
            raise ValueError(f"invalid distribution range: {text!r}")
        start, stop = (int(bound) for bound in match.groups())
        if start >= stop:
            raise ValueError(
                f"a distribution needs at least one value, but {start}..{stop} has none"
            )
        return EDist(f"{start}..{stop}")

    def dist_indep(self, expr: Expr) -> EDistIndep:
        return EDistIndep(expr)

    def vector(self, *elems: Expr) -> EVec:
        return EVec(tuple(elems))

    def variable(self, name) -> EVar:
        return EVar(str(name))


def parse(source: str) -> Prog:
    """Parse ``source`` with ``grammar_v3.lark`` into the exact ``Syntax.thy`` AST."""
    try:
        return _ToSyntax().transform(_get_parser().parse(source))
    except (LarkError, ValueError) as exc:
        raise ParseError(str(exc)) from exc


# ---------------------------------------------------------------------------
# MLIR_pre Elaboration
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ElaborationResult:
    prog: Prog
    mlir_pre: str
    return_type: ScalarTy


class _Builder:
    def __init__(self) -> None:
        self._next_id = 0
        self._lines: list[str] = []
        # Variable -> (alloca SSA name, current MLIR type)
        self._slots: dict[str, tuple[str, Ty]] = {}

    def _fresh(self) -> str:
        ssa = f"%{self._next_id}"
        self._next_id += 1
        return ssa

    def _emit(self, line: str) -> None:
        self._lines.append(f"    {line}")

    def _slot_for(self, name: str, ty: Ty) -> str:
        existing = self._slots.get(name)
        if existing is not None and existing[1] == ty:
            return existing[0]
        slot = self._fresh()
        self._emit(f"{slot} = memref.alloca() : memref<{ty.mlir}>")
        self._slots[name] = (slot, ty)
        return slot

    def _emit_op(self, op: BinOp, lhs: str, lty: Ty, rhs: str, rty: Ty) -> tuple[str, Ty]:
        res_ty = type_of_op(op, lty, rty)
        res = self._fresh()
        if op == "mul" and isinstance(lty, VecTy) and isinstance(rty, VecTy):
            self._emit(f"{res} = vdist.dot {lhs}, {rhs} : {lty.mlir}, {rty.mlir} -> {res_ty.mlir}")
        else:
            self._emit(f"{res} = vdist.{op} {lhs}, {rhs} : {lty.mlir}, {rty.mlir} -> {res_ty.mlir}")
        return res, res_ty

    def emit_expr(self, expr: Expr) -> tuple[str, Ty]:
        if isinstance(expr, EReal):
            ssa = self._fresh()
            self._emit(
                f"{ssa} = vdist.const #vdist.rat<{expr.value.numerator}, {expr.value.denominator}> : !vdist.real"
            )
            return ssa, REAL
        if isinstance(expr, EVar):
            entry = self._slots.get(expr.name)
            if entry is None:
                raise ElaborationError(f"unbound variable {expr.name!r}")
            slot, ty = entry
            ssa = self._fresh()
            self._emit(f"{ssa} = memref.load {slot}[] : memref<{ty.mlir}>")
            return ssa, ty
        if isinstance(expr, EDist):
            ssa = self._fresh()
            self._emit(f'{ssa} = vdist.dist "{expr.law}" : !vdist.dist<!vdist.real>')
            return ssa, DIST
        if isinstance(expr, EDistIndep):
            val, ty = self.emit_expr(expr.expr)
            if ty != DIST:
                raise ElaborationError(
                    f"dist(...) re-preparation requires {DIST.mlir}, got {ty.mlir}"
                )
            ssa = self._fresh()
            self._emit(f"{ssa} = vdist.instance {val} : {DIST.mlir} -> {DIST.mlir}")
            return ssa, DIST
        if isinstance(expr, EOp):
            lhs, lty = self.emit_expr(expr.lhs)
            rhs, rty = self.emit_expr(expr.rhs)
            return self._emit_op(expr.op, lhs, lty, rhs, rty)
        if isinstance(expr, EVec):
            if not expr.elements:
                raise ElaborationError("vector must be non-empty")
            vals: list[str] = []
            tys: list[ScalarTy] = []
            for elem in expr.elements:
                v, ty = self.emit_expr(elem)
                if not isinstance(ty, ScalarTy):
                    raise ElaborationError(f"nested vectors are not permitted: {ty.mlir}")
                vals.append(v)
                tys.append(ty)
            vec_ty = VecTy(tuple(tys))
            ssa = self._fresh()
            val_list = ", ".join(vals)
            ty_list = ", ".join(t.mlir for t in tys)
            self._emit(f"{ssa} = vdist.vec ({val_list}) : ({ty_list}) -> {vec_ty.mlir}")
            return ssa, vec_ty
        raise TypeError(f"unexpected expr node: {expr!r}")

    def emit_stmt(self, stmt: Stmt) -> None:
        if isinstance(stmt, SAssign):
            val, ty = self.emit_expr(stmt.expr)
            slot = self._slot_for(stmt.name, ty)
            self._emit(f"memref.store {val}, {slot}[] : memref<{ty.mlir}>")
            return

        if isinstance(stmt, SUpdate):
            entry = self._slots.get(stmt.name)
            if entry is None:
                raise ElaborationError(f"unbound variable {stmt.name!r} in update")
            slot, target_ty = entry
            rhs_val, rhs_ty = self.emit_expr(stmt.expr)
            if stmt.op in ("mul", "div") and not isinstance(rhs_ty, ScalarTy):
                raise ElaborationError(f"update '{stmt.op}=' requires scalar rhs, got {rhs_ty.mlir}")
            lhs_val = self._fresh()
            self._emit(f"{lhs_val} = memref.load {slot}[] : memref<{target_ty.mlir}>")
            res_val, res_ty = self._emit_op(stmt.op, lhs_val, target_ty, rhs_val, rhs_ty)
            target_slot = self._slot_for(stmt.name, res_ty)
            self._emit(f"memref.store {res_val}, {target_slot}[] : memref<{res_ty.mlir}>")
            return

        if isinstance(stmt, SExpr):
            self.emit_expr(stmt.expr)
            return

        raise TypeError(f"unexpected stmt node: {stmt!r}")

    def build(self, prog: Prog) -> ElaborationResult:
        for stmt in prog.stmts:
            self.emit_stmt(stmt)
        ret_val, ret_ty = self.emit_expr(prog.ret)
        if not isinstance(ret_ty, ScalarTy):
            raise ElaborationError(f"return expression must have scalar type, got {ret_ty.mlir}")
        self._emit(f"vdist.return {ret_val} : {ret_ty.mlir}")
        body = "\n".join(self._lines)
        mlir = f"module {{\n  func.func @main() -> {ret_ty.mlir} {{\n{body}\n  }}\n}}\n"
        return ElaborationResult(prog=prog, mlir_pre=mlir, return_type=ret_ty)


def elaborate(source: str) -> ElaborationResult:
    """Parse ``source`` and elaborate it to ``MLIR_pre``."""
    prog = parse(source)
    return _Builder().build(prog)
