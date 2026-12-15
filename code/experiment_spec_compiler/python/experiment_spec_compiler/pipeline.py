"""Switchable Stage 1 MLIR pass spine invoking ``spec-compiler-opt``."""

from __future__ import annotations

from dataclasses import dataclass
import os
from pathlib import Path
import subprocess
from typing import Mapping, Sequence

from experiment_spec_compiler.elaborate import ElaborationResult, elaborate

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
    elaboration: ElaborationResult
    passes: tuple[str, ...]
    mlir_pre: str
    mlir_post: str
    stages: tuple[tuple[str, str], ...] = ()


def find_opt_binary() -> Path:
    env_bin = os.environ.get("SPEC_COMPILER_OPT")
    if env_bin:
        candidate = Path(env_bin)
        if candidate.is_file():
            return candidate
        raise PipelineError(f"SPEC_COMPILER_OPT does not exist: {candidate}")

    code_dir = Path(__file__).resolve().parents[3]
    candidate = code_dir / "build" / "experiment_spec_compiler" / "spec-compiler-opt"
    if candidate.is_file():
        return candidate
    raise PipelineError(
        f"spec-compiler-opt not found at {candidate}; run code/experiment_spec_compiler/cpp/build.sh first"
    )


def resolve_passes(
    passes: Sequence[str] | None = None,
    enabled: Mapping[str, bool] | None = None,
    skip: Sequence[str] = (),
    rewrites: bool = False,
) -> tuple[str, ...]:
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
    selected: list[str] = []
    for name in base:
        if name in skip_set:
            continue
        if enabled is not None and not enabled.get(name, True):
            continue
        selected.append(name)
    return tuple(selected)


def run_opt(
    mlir_text: str,
    passes: Sequence[str] = SPINE_PASSES,
    opt_bin: Path | None = None,
) -> str:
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
    enabled: Mapping[str, bool] | None = None,
    skip: Sequence[str] = (),
    rewrites: bool = False,
    record_stages: bool = False,
    opt_bin: Path | None = None,
    validator_bin: Path | None = None,
) -> CompileResult:
    elab = elaborate(source, validator_bin=validator_bin)
    selected = resolve_passes(passes=passes, enabled=enabled, skip=skip, rewrites=rewrites)
    if not record_stages:
        mlir_post = run_opt(elab.mlir_pre, selected, opt_bin=opt_bin) if selected else elab.mlir_pre
        return CompileResult(
            elaboration=elab,
            passes=selected,
            mlir_pre=elab.mlir_pre,
            mlir_post=mlir_post,
        )

    current = elab.mlir_pre
    stage_list: list[tuple[str, str]] = []
    for pass_name in selected:
        current = run_opt(current, (pass_name,), opt_bin=opt_bin)
        stage_list.append((pass_name, current))
    return CompileResult(
        elaboration=elab,
        passes=selected,
        mlir_pre=elab.mlir_pre,
        mlir_post=current,
        stages=tuple(stage_list),
    )
