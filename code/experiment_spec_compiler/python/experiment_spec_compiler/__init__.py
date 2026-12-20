"""Specification-driven MLIR compiler experiment for ``Syntax.thy`` / ``BigStep.thy``.

Thin Python orchestration around the Isabelle/PolyML ``spec-validator`` CLI
and the C++ ``spec-compiler-opt --mlir-print-op-generic`` pass spine.
"""

from experiment_spec_compiler.pipeline import (
    REG_LOWERING_PASSES,
    REWRITE_SPINE_PASSES,
    SPINE_PASSES,
    CompileResult,
    PipelineError,
    RegCompileResult,
    compile_program,
    compile_to_reg,
    find_opt_binary,
    resolve_passes,
    resolve_reg_passes,
    run_opt,
)
from experiment_spec_compiler.validator import (
    CertificationResult,
    ElaborationError,
    ParseError,
    certify,
    certify_reg,
    elaborate,
    find_validator_binary,
    resolve_instances_verified,
    roundtrip_mlir,
    roundtrip_reg,
    roundtrip_src,
)

__all__ = [
    "CertificationResult",
    "CompileResult",
    "ElaborationError",
    "ParseError",
    "PipelineError",
    "REG_LOWERING_PASSES",
    "REWRITE_SPINE_PASSES",
    "RegCompileResult",
    "SPINE_PASSES",
    "certify",
    "certify_reg",
    "compile_program",
    "compile_to_reg",
    "elaborate",
    "find_opt_binary",
    "find_validator_binary",
    "resolve_instances_verified",
    "resolve_passes",
    "resolve_reg_passes",
    "roundtrip_mlir",
    "roundtrip_reg",
    "roundtrip_src",
    "run_opt",
]
