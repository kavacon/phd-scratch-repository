"""Exact ``Syntax.thy`` parser, ``Types.thy`` typechecker, and ``MLIR_pre`` elaborator."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import re
from typing import Literal, Union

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
class EOp:
    op: BinOp
    lhs: Expr
    rhs: Expr


@dataclass(frozen=True)
class EVec:
    elements: tuple[Expr, ...]


Expr = Union[EReal, EVar, EDist, EOp, EVec]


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
# Lexer & Recursive-Descent Parser
# ---------------------------------------------------------------------------

_TOKEN_SPEC = [
    ("WS", r"[ \t\r\n]+"),
    ("COMMENT", r"#[^\n]*"),
    ("NUMBER", r"\d+(?:\.\d+)?"),
    ("IDENT", r"[a-zA-Z_][a-zA-Z0-9_]*"),
    ("UPDATE_OP", r"\+=|-=|\*=|/="),
    ("OP", r"[+\-*/=]"),
    ("LPAREN", r"\("),
    ("RPAREN", r"\)"),
    ("LBRACK", r"\["),
    ("RBRACK", r"\]"),
    ("COMMA", r","),
    ("SEMI", r";"),
    ("MISMATCH", r"."),
]
_TOKEN_RE = re.compile("|".join(f"(?P<{name}>{pattern})" for name, pattern in _TOKEN_SPEC))
_RESERVED = {"dist": "DIST", "return": "RETURN"}
_OP_MAP: dict[str, BinOp] = {"+": "add", "-": "sub", "*": "mul", "/": "div"}
_UPDATE_MAP: dict[str, BinOp] = {"+=": "add", "-=": "sub", "*=": "mul", "/=": "div"}


@dataclass(frozen=True)
class _Token:
    kind: str
    value: str
    pos: int


def _tokenize(source: str) -> list[_Token]:
    tokens: list[_Token] = []
    for m in _TOKEN_RE.finditer(source):
        kind = m.lastgroup
        assert kind is not None
        value = m.group()
        if kind in ("WS", "COMMENT"):
            continue
        if kind == "MISMATCH":
            raise ParseError(f"unexpected character {value!r} at offset {m.start()}")
        if kind == "IDENT":
            kind = _RESERVED.get(value, "IDENT")
        elif kind == "OP" and value == "=":
            kind = "EQ"
        tokens.append(_Token(kind, value, m.start()))
    tokens.append(_Token("EOF", "", len(source)))
    return tokens


class _Parser:
    def __init__(self, tokens: list[_Token]) -> None:
        self.tokens = tokens
        self.pos = 0

    def peek(self, offset: int = 0) -> _Token:
        idx = self.pos + offset
        return self.tokens[idx] if idx < len(self.tokens) else self.tokens[-1]

    def advance(self) -> _Token:
        tok = self.tokens[self.pos]
        self.pos += 1
        return tok

    def expect(self, kind: str, desc: str | None = None) -> _Token:
        tok = self.peek()
        if tok.kind != kind:
            label = desc or kind
            raise ParseError(f"expected {label}, got {tok.kind} ({tok.value!r}) at offset {tok.pos}")
        self.pos += 1
        return tok

    def parse_program(self) -> Prog:
        stmts: list[Stmt] = []
        while self.peek().kind != "RETURN":
            if self.peek().kind == "EOF":
                raise ParseError("program must end with 'return <expr>;'")
            stmts.append(self.parse_stmt())
        self.expect("RETURN", "'return'")
        ret_expr = self.parse_expr()
        self.expect("SEMI", "';'")
        self.expect("EOF", "end of input")
        return Prog(tuple(stmts), ret_expr)

    def parse_stmt(self) -> Stmt:
        tok = self.peek()
        nxt = self.peek(1)
        if tok.kind == "IDENT" and nxt.kind == "EQ":
            name = self.advance().value
            self.advance()
            expr = self.parse_expr()
            self.expect("SEMI", "';'")
            return SAssign(name, expr)
        if tok.kind == "IDENT" and nxt.kind == "UPDATE_OP":
            name = self.advance().value
            op_tok = self.advance()
            expr = self.parse_expr()
            self.expect("SEMI", "';'")
            return SUpdate(name, _UPDATE_MAP[op_tok.value], expr)
        expr = self.parse_expr()
        self.expect("SEMI", "';'")
        return SExpr(expr)

    def parse_expr(self) -> Expr:
        return self.parse_add()

    def parse_add(self) -> Expr:
        lhs = self.parse_mul()
        while self.peek().kind == "OP" and self.peek().value in ("+", "-"):
            op_tok = self.advance()
            rhs = self.parse_mul()
            lhs = EOp(_OP_MAP[op_tok.value], lhs, rhs)
        return lhs

    def parse_mul(self) -> Expr:
        lhs = self.parse_unary()
        while self.peek().kind == "OP" and self.peek().value in ("*", "/"):
            op_tok = self.advance()
            rhs = self.parse_unary()
            lhs = EOp(_OP_MAP[op_tok.value], lhs, rhs)
        return lhs

    def parse_unary(self) -> Expr:
        if self.peek().kind == "OP" and self.peek().value == "-":
            self.advance()
            if self.peek().kind == "NUMBER":
                num_tok = self.advance()
                return EReal(-Fraction(num_tok.value))
            operand = self.parse_unary()
            return EOp("sub", EReal(Fraction(0)), operand)
        return self.parse_primary()

    def parse_primary(self) -> Expr:
        tok = self.peek()
        if tok.kind == "NUMBER":
            self.advance()
            return EReal(Fraction(tok.value))
        if tok.kind == "DIST":
            self.advance()
            self.expect("LPAREN", "'('")
            law_tok = self.expect("IDENT", "distribution law identifier")
            self.expect("RPAREN", "')'")
            return EDist(law_tok.value)
        if tok.kind == "IDENT":
            self.advance()
            return EVar(tok.value)
        if tok.kind == "LBRACK":
            self.advance()
            if self.peek().kind == "RBRACK":
                raise ParseError(f"empty vector '[]' is forbidden at offset {self.peek().pos}")
            elems = [self.parse_expr()]
            while self.peek().kind == "COMMA":
                self.advance()
                elems.append(self.parse_expr())
            self.expect("RBRACK", "']'")
            return EVec(tuple(elems))
        if tok.kind == "LPAREN":
            self.advance()
            inner = self.parse_expr()
            self.expect("RPAREN", "')'")
            return inner
        raise ParseError(f"unexpected token {tok.kind} ({tok.value!r}) at offset {tok.pos}")


def parse(source: str) -> Prog:
    """Parse ``source`` according to the exact ``Syntax.thy`` grammar."""
    return _Parser(_tokenize(source)).parse_program()


# ---------------------------------------------------------------------------
# MLIR_pre Elaboration
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ElaborationResult:
    prog: Prog
    mlir_pre: str
    return_type: ScalarTy


def _is_var_or_dist(expr: Expr) -> bool:
    return isinstance(expr, (EVar, EDist))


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

    def _commit_assign_scalar(self, expr: Expr, val: str, ty: ScalarTy) -> str:
        if _is_var_or_dist(expr) or ty == REAL:
            return val
        inst = self._fresh()
        self._emit(f"{inst} = vdist.instance {val} : {ty.mlir} -> {ty.mlir}")
        return inst

    def _reprep_vec(self, vec_val: str, vec_ty: VecTy) -> str:
        if all(elem == REAL for elem in vec_ty.elements):
            return vec_val
        repacked: list[str] = []
        for idx, elem_ty in enumerate(vec_ty.elements):
            extracted = self._fresh()
            self._emit(f"{extracted} = vdist.extract {vec_val}[{idx}] : {vec_ty.mlir} -> {elem_ty.mlir}")
            if elem_ty == DIST:
                inst = self._fresh()
                self._emit(f"{inst} = vdist.instance {extracted} : {elem_ty.mlir} -> {elem_ty.mlir}")
                repacked.append(inst)
            else:
                repacked.append(extracted)
        res = self._fresh()
        val_list = ", ".join(repacked)
        ty_list = ", ".join(t.mlir for t in vec_ty.elements)
        self._emit(f"{res} = vdist.vec ({val_list}) : ({ty_list}) -> {vec_ty.mlir}")
        return res

    def emit_stmt(self, stmt: Stmt) -> None:
        if isinstance(stmt, SAssign):
            expr = stmt.expr
            if isinstance(expr, EVec):
                if not expr.elements:
                    raise ElaborationError("vector must be non-empty")
                vals: list[str] = []
                tys: list[ScalarTy] = []
                for elem in expr.elements:
                    v, ty = self.emit_expr(elem)
                    if not isinstance(ty, ScalarTy):
                        raise ElaborationError(f"nested vectors are not permitted: {ty.mlir}")
                    vals.append(self._commit_assign_scalar(elem, v, ty))
                    tys.append(ty)
                vec_ty = VecTy(tuple(tys))
                vec_ssa = self._fresh()
                val_list = ", ".join(vals)
                ty_list = ", ".join(t.mlir for t in tys)
                self._emit(f"{vec_ssa} = vdist.vec ({val_list}) : ({ty_list}) -> {vec_ty.mlir}")
                slot = self._slot_for(stmt.name, vec_ty)
                self._emit(f"memref.store {vec_ssa}, {slot}[] : memref<{vec_ty.mlir}>")
                return

            val, ty = self.emit_expr(expr)
            if isinstance(ty, ScalarTy):
                final_val = self._commit_assign_scalar(expr, val, ty)
            else:
                final_val = val if _is_var_or_dist(expr) else self._reprep_vec(val, ty)
            slot = self._slot_for(stmt.name, ty)
            self._emit(f"memref.store {final_val}, {slot}[] : memref<{ty.mlir}>")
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
