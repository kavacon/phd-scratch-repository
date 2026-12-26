"""Switchable MLIR pass spine invoking ``spec-compiler-opt --mlir-print-op-generic``."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import subprocess
from typing import Sequence

from experiment_spec_compiler.circuit_eval import (
    CircuitEquivResult,
    CircuitMetrics,
    get_circuit_backend,
)
from experiment_spec_compiler.validator import (
    _find_tool,
    elaborate,
    emit_circuit,
    resolve_instances_verified,
    roundtrip_circuit,
    roundtrip_mlir,
    roundtrip_reg,
)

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

REG_LOWERING_PASSES: tuple[str, ...] = (
    "vdist-scalarize",
    "vdist-to-vreg",
    "vreg-schedule-release",
    "vreg-assign-qubits",
)

FUNC_PASS_NAMES: frozenset[str] = frozenset(
    {
        "vdist-rewrites",
        "cse",
        "canonicalize",
        "resolve-vdist-instances",
        *REG_LOWERING_PASSES,
    }
)


class PipelineError(RuntimeError):
    """Raised when ``spec-compiler-opt`` is missing or fails."""


@dataclass(frozen=True)
class CompileResult:
    passes: tuple[str, ...]
    mlir_pre: str
    mlir_post: str
    stages: tuple[tuple[str, str], ...] = ()


@dataclass(frozen=True)
class RegCompileResult:
    passes: tuple[str, ...]
    reg_passes: tuple[str, ...]
    mlir_pre: str
    mlir_post: str
    mlir_reg: str
    stages: tuple[tuple[str, str], ...] = ()


@dataclass(frozen=True)
class CircuitCompileResult:
    passes: tuple[str, ...]
    reg_passes: tuple[str, ...]
    mlir_pre: str
    mlir_post: str
    mlir_reg: str
    qasm2: str
    circuit_backend: str
    circuit_trusted_in_coq: bool
    optimized_qasm2: str | None = None
    metrics: CircuitMetrics | None = None
    opt_metrics: CircuitMetrics | None = None
    equiv: CircuitEquivResult | None = None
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


def resolve_reg_passes(
    strategy: str = "lazy",
    budget: int | None = None,
) -> tuple[str, ...]:
    """Compute the ordered tuple of Stretch Goal S2 ``vreg`` lowering passes."""
    if strategy not in ("lazy", "eager"):
        raise ValueError(f"invalid release strategy {strategy!r}; expected 'lazy' or 'eager'")
    if budget is not None and budget <= 0:
        raise ValueError(f"budget must be positive when specified, got {budget}")

    rel_opts = [f"strategy={strategy}"]
    if budget is not None:
        rel_opts.append(f"budget={budget}")
    release_pass = f"vreg-schedule-release{{{' '.join(rel_opts)}}}"
    assign_pass = (
        f"vreg-assign-qubits{{budget={budget}}}"
        if budget is not None
        else "vreg-assign-qubits"
    )
    return ("vdist-scalarize", "vdist-to-vreg", release_pass, assign_pass)


def _format_opt_flags(passes: Sequence[str]) -> list[str]:
    if not any("{" in p for p in passes):
        return [f"--{p}" for p in passes]
    elems = [
        f"func.func({p})" if p.split("{", 1)[0] in FUNC_PASS_NAMES else p
        for p in passes
    ]
    return [f"--pass-pipeline=builtin.module({','.join(elems)})"]


def run_opt(
    mlir_text: str,
    passes: Sequence[str] = SPINE_PASSES,
    opt_bin: Path | None = None,
) -> str:
    """Run ``spec-compiler-opt --mlir-print-op-generic`` with ``passes`` over ``mlir_text``."""
    binary = opt_bin or find_opt_binary()
    flags = [*_format_opt_flags(passes), "--mlir-print-op-generic"]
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
    verified_instances: bool = False,
    record_stages: bool = False,
    opt_bin: Path | None = None,
    validator_bin: Path | None = None,
) -> CompileResult:
    """Elaborate ``source`` to ``MLIR_pre`` and run the requested pass spine."""
    mlir_pre = elaborate(source, validator_bin=validator_bin)
    selected = resolve_passes(passes=passes, skip=skip, rewrites=rewrites)
    if not record_stages and not (verified_instances and "resolve-vdist-instances" in selected):
        mlir_post = run_opt(mlir_pre, selected, opt_bin=opt_bin) if selected else mlir_pre
        return CompileResult(
            passes=selected,
            mlir_pre=mlir_pre,
            mlir_post=mlir_post,
        )

    current = mlir_pre
    stage_list: list[tuple[str, str]] = []
    for pass_name in selected:
        if verified_instances and pass_name == "resolve-vdist-instances":
            current = resolve_instances_verified(current, validator_bin=validator_bin)
        else:
            current = run_opt(current, (pass_name,), opt_bin=opt_bin)
        if record_stages:
            stage_list.append((pass_name, current))
    return CompileResult(
        passes=selected,
        mlir_pre=mlir_pre,
        mlir_post=current,
        stages=tuple(stage_list),
    )


def compile_to_reg(
    source: str,
    *,
    passes: Sequence[str] | None = None,
    skip: Sequence[str] = (),
    rewrites: bool = False,
    strategy: str = "lazy",
    budget: int | None = None,
    verified_instances: bool = False,
    roundtrip_check: bool = True,
    record_stages: bool = False,
    opt_bin: Path | None = None,
    validator_bin: Path | None = None,
) -> RegCompileResult:
    """Compile ``source`` through ``vdist`` into finite-width generic ``vreg`` MLIR."""
    vdist_res = compile_program(
        source,
        passes=passes,
        skip=skip,
        rewrites=rewrites,
        verified_instances=verified_instances,
        record_stages=record_stages,
        opt_bin=opt_bin,
        validator_bin=validator_bin,
    )
    if roundtrip_check:
        roundtrip_mlir(vdist_res.mlir_post, validator_bin=validator_bin)

    reg_passes = resolve_reg_passes(strategy=strategy, budget=budget)
    stage_list = list(vdist_res.stages)
    if not record_stages:
        mlir_reg = run_opt(vdist_res.mlir_post, reg_passes, opt_bin=opt_bin)
    else:
        mlir_reg = vdist_res.mlir_post
        for reg_pass in reg_passes:
            mlir_reg = run_opt(mlir_reg, (reg_pass,), opt_bin=opt_bin)
            stage_list.append((reg_pass, mlir_reg))

    if roundtrip_check:
        roundtrip_reg(mlir_reg, validator_bin=validator_bin)

    return RegCompileResult(
        passes=vdist_res.passes,
        reg_passes=reg_passes,
        mlir_pre=vdist_res.mlir_pre,
        mlir_post=vdist_res.mlir_post,
        mlir_reg=mlir_reg,
        stages=tuple(stage_list),
    )


def compile_to_circuit(
    source: str,
    *,
    passes: Sequence[str] | None = None,
    skip: Sequence[str] = (),
    rewrites: bool = False,
    strategy: str = "lazy",
    budget: int | None = None,
    verified_instances: bool = False,
    roundtrip_check: bool = True,
    record_stages: bool = False,
    optimize_circuit: bool = False,
    circuit_backend: str = "pyzx",
    opt_bin: Path | None = None,
    validator_bin: Path | None = None,
) -> CircuitCompileResult:
    """Compile ``source`` through ``vreg`` into OpenQASM 2.0 and optional backend optimization."""
    backend = get_circuit_backend(circuit_backend)
    if optimize_circuit and not backend.available() and backend.name != "voqc":
        raise PipelineError(
            f"Circuit backend {backend.name!r} is not available in this environment"
        )

    reg_res = compile_to_reg(
        source,
        passes=passes,
        skip=skip,
        rewrites=rewrites,
        strategy=strategy,
        budget=budget,
        verified_instances=verified_instances,
        roundtrip_check=roundtrip_check,
        record_stages=record_stages,
        opt_bin=opt_bin,
        validator_bin=validator_bin,
    )
    qasm2_text = emit_circuit(reg_res.mlir_reg, validator_bin=validator_bin)
    if roundtrip_check:
        roundtrip_circuit(qasm2_text, validator_bin=validator_bin)

    metrics: CircuitMetrics | None = None
    optimized_qasm2: str | None = None
    opt_metrics: CircuitMetrics | None = None
    equiv: CircuitEquivResult | None = None

    if optimize_circuit:
        opt_res = backend.optimize(qasm2_text)
        optimized_qasm2 = opt_res.qasm2
        metrics = opt_res.metrics_before
        opt_metrics = opt_res.metrics_after
        equiv = backend.verify_equiv(qasm2_text, optimized_qasm2)
        if not equiv.equivalent:
            raise PipelineError(
                f"Circuit optimization equivalence check failed ({backend.name}): {equiv.details}"
            )
    elif backend.available() and backend.name != "voqc":
        metrics = backend.metrics(qasm2_text)

    return CircuitCompileResult(
        passes=reg_res.passes,
        reg_passes=reg_res.reg_passes,
        mlir_pre=reg_res.mlir_pre,
        mlir_post=reg_res.mlir_post,
        mlir_reg=reg_res.mlir_reg,
        qasm2=qasm2_text,
        circuit_backend=backend.name,
        circuit_trusted_in_coq=backend.trusted_in_coq,
        optimized_qasm2=optimized_qasm2,
        metrics=metrics,
        opt_metrics=opt_metrics,
        equiv=equiv,
        stages=reg_res.stages,
    )
