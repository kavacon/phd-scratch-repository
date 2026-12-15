"""Specification-driven MLIR compiler experiment for ``Syntax.thy`` / ``BigStep.thy``.

Question: Can a stripped-back MLIR compiler (``vdist`` dialect, SSA promotion,
standard constant/CSE/DCE passes, and history-replay instance resolution) built
directly from the mechanised big-step random-variable semantics without
quantum-register or bitwidth assumptions preserve observational equivalence from
surface AST through ``MLIR_pre`` and ``MLIR_post`` and support compositional
certification?
"""

from experiment_spec_compiler.elaborate import (
    ElaborationError,
    ElaborationResult,
    ParseError,
    elaborate,
)
from experiment_spec_compiler.pipeline import (
    REWRITE_SPINE_PASSES,
    SPINE_PASSES,
    CompileResult,
    PipelineError,
    compile_program,
    find_opt_binary,
    resolve_passes,
    run_opt,
)
from experiment_spec_compiler.validate import (
    CertificationResult,
    certify,
    find_validator_binary,
    roundtrip_mlir,
    roundtrip_src,
)

__all__ = [
    "CertificationResult",
    "CompileResult",
    "ElaborationError",
    "ElaborationResult",
    "ParseError",
    "PipelineError",
    "REWRITE_SPINE_PASSES",
    "SPINE_PASSES",
    "certify",
    "compile_program",
    "elaborate",
    "find_opt_binary",
    "find_validator_binary",
    "resolve_passes",
    "roundtrip_mlir",
    "roundtrip_src",
    "run_opt",
]
