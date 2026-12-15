"""Specification-driven MLIR compiler experiment for ``Syntax.thy`` / ``BigStep.thy``.

Thin Python orchestration around the Isabelle/PolyML ``spec-validator`` CLI
and the C++ ``spec-compiler-opt --mlir-print-op-generic`` pass spine.
"""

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
from experiment_spec_compiler.validator import (
    CertificationResult,
    ElaborationError,
    ParseError,
    certify,
    elaborate,
    find_validator_binary,
    roundtrip_mlir,
    roundtrip_src,
)

__all__ = [
    "CertificationResult",
    "CompileResult",
    "ElaborationError",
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
