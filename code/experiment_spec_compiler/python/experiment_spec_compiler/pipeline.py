"""Switchable MLIR pass spine invoking ``spec-compiler-opt --mlir-print-op-generic``."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import subprocess
from typing import Sequence

from experiment_spec_compiler.validator import _find_tool, elaborate

SPINE_PASSES: tuple[str, ...] = (
    "mem2reg",
    "sccp",
    "cse",
    "canonicalize",
    "resolve-vdist-instances",
)

REWRITE_SPINE_PASSES: tuple[str, ...] = (
    "mem2reg",
    "sccp",
    "vdist-rewrites",
    "cse",
    "canonicalize",
    "resolve-vdist-instances",
)


class PipelineError(RuntimeError):
    """Raised when ``spec-compiler-opt`` is missing or fails."""


@dataclass(frozen=True)
class CompileResult:
    passes: tuple[str, ...]
    mlir_pre: str
    mlir_post: str
    stages: tuple[tuple[str, str], ...] = ()


def find_opt_binary() -> Path:
    """Locate the compiled ``spec-compiler-opt`` MLIR pass-driver binary."""
    return _find_tool(
        "spec-compiler-opt",
        "SPEC_COMPILER_OPT",
        "code/experiment_spec_compiler/cpp/build.sh",
        error_cls=PipelineError,
    )


def resolve_passes(
    passes: Sequence[str] | None = None,
    skip: Sequence[str] = (),
    rewrites: bool = False,
) -> tuple[str, ...]:
    """Compute the ordered tuple of pass names after applying ``rewrites`` and ``skip``."""
    if passes is None:
        base = REWRITE_SPINE_PASSES if rewrites else SPINE_PASSES
    else:
        base_list = list(passes)
        if rewrites and "vdist-rewrites" not in base_list:
            for anchor in ("cse", "canonicalize", "resolve-vdist-instances"):
                if anchor in base_list:
                    base_list.insert(base_list.index(anchor), "vdist-rewrites")
                    break
            else:
                base_list.append("vdist-rewrites")
        base = tuple(base_list)
    skip_set = set(skip)
    return tuple(name for name in base if name not in skip_set)


def run_opt(
    mlir_text: str,
    passes: Sequence[str] = SPINE_PASSES,
    opt_bin: Path | None = None,
) -> str:
    """Run ``spec-compiler-opt --mlir-print-op-generic`` with ``passes`` over ``mlir_text``."""
    binary = opt_bin or find_opt_binary()
    flags = [f"--{p}" for p in passes]
    flags.append("--mlir-print-op-generic")
    proc = subprocess.run(
        [str(binary), *flags],
        input=mlir_text,
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise PipelineError(
            f"spec-compiler-opt failed ({proc.returncode}) with flags {flags}:\n{proc.stderr.strip()}"
        )
    return proc.stdout


def compile_program(
    source: str,
    *,
    passes: Sequence[str] | None = None,
    skip: Sequence[str] = (),
    rewrites: bool = False,
    record_stages: bool = False,
    opt_bin: Path | None = None,
    validator_bin: Path | None = None,
) -> CompileResult:
    """Elaborate ``source`` to ``MLIR_pre`` and run the requested pass spine."""
    mlir_pre = elaborate(source, validator_bin=validator_bin)
    selected = resolve_passes(passes=passes, skip=skip, rewrites=rewrites)
    if not record_stages:
        mlir_post = run_opt(mlir_pre, selected, opt_bin=opt_bin) if selected else mlir_pre
        return CompileResult(
            passes=selected,
            mlir_pre=mlir_pre,
            mlir_post=mlir_post,
        )

    current = mlir_pre
    stage_list: list[tuple[str, str]] = []
    for pass_name in selected:
        current = run_opt(current, (pass_name,), opt_bin=opt_bin)
        stage_list.append((pass_name, current))
    return CompileResult(
        passes=selected,
        mlir_pre=mlir_pre,
        mlir_post=current,
        stages=tuple(stage_list),
    )
