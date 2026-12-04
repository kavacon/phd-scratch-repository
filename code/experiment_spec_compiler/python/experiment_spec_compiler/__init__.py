"""Specification-driven MLIR compiler experiment for ``Syntax.thy`` / ``BigStep.thy``.

Question: Can a stripped-back MLIR compiler (``vdist`` dialect, SSA promotion,
standard constant/CSE/DCE passes, and history-replay instance resolution) built
directly from the mechanised big-step random-variable semantics without
quantum-register or bitwidth assumptions preserve observational equivalence from
surface AST through ``MLIR_pre`` and ``MLIR_post`` and support compositional
certification?
"""

from experiment_spec_compiler.elaborate import (
    DIST,
    REAL,
    BinOp,
    EDist,
    EOp,
    EReal,
    EVar,
    EVec,
    ElaborationError,
    ElaborationResult,
    Expr,
    ParseError,
    Prog,
    SAssign,
    SExpr,
    SUpdate,
    ScalarTy,
    Stmt,
    Ty,
    VecTy,
    elaborate,
    parse,
)
from experiment_spec_compiler.pipeline import (
    SPINE_PASSES,
    CompileResult,
    PipelineError,
    compile_program,
    find_opt_binary,
    run_opt,
)

__all__ = [
    "BinOp",
    "CompileResult",
    "DIST",
    "EDist",
    "EOp",
    "EReal",
    "EVar",
    "EVec",
    "ElaborationError",
    "ElaborationResult",
    "Expr",
    "ParseError",
    "PipelineError",
    "Prog",
    "REAL",
    "SAssign",
    "SExpr",
    "SPINE_PASSES",
    "SUpdate",
    "ScalarTy",
    "Stmt",
    "Ty",
    "VecTy",
    "compile_program",
    "elaborate",
    "find_opt_binary",
    "parse",
    "run_opt",
]
