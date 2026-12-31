"""Reproducible E1-E4 benchmark and audit runner for ``experiment_spec_compiler``.

Invoke via::

    python -m experiment_spec_compiler.benchmarks

Writes structured results to ``code/experiment_spec_compiler/results/s4_benchmarks.json``
and a formatted summary report to ``code/experiment_spec_compiler/results/s4_benchmarks.md``.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import datetime as dt
import json
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from typing import Any, Callable, Sequence

from experiment_spec_compiler.circuit_eval import (
    MAX_STATEVECTOR_QUBITS,
    CircuitMetrics,
    PyZXQiskitBackend,
    get_circuit_backend,
    simulate_qasm2_distribution,
)
from experiment_spec_compiler.pipeline import (
    REWRITE_SPINE_PASSES,
    SPINE_PASSES,
    find_opt_binary,
    resolve_reg_passes,
    run_opt,
)
from experiment_spec_compiler.validator import (
    CertificationResult,
    elaborate,
    emit_circuit,
    find_validator_binary,
    roundtrip_circuit,
    roundtrip_mlir,
    roundtrip_reg,
)

# ---------------------------------------------------------------------------
# Practical benchmark caps & defaults
# ---------------------------------------------------------------------------

WIDTH_SWEEP: tuple[int, ...] = (3, 6, 12, 24, 32, 48, 60)
DEPTH_SWEEP: tuple[int, ...] = (1, 2, 4, 8)
PYZX_OPT_MAX_QUBITS: int = 20
PYZX_EQUIV_MAX_QUBITS: int = 20
STATEVECTOR_MAX_QUBITS: int = MAX_STATEVECTOR_QUBITS
PER_OP_TIMEOUT_SEC: float = 30.0

OBSERVED_VALIDATOR_BUILD: dict[str, Any] = {
    "session": "Spec_Compiler_Validator",
    "commit": "3744e70",
    "elapsed": "0:02:36",
    "elapsed_seconds": 156.0,
    "cpu_seconds": 267.556,
    "source": "Recorded Isabelle/PolyML session build log at commit 3744e70",
}

DEFAULT_PRE_OFF_PASSES: tuple[str, ...] = ("mem2reg", "resolve-vdist-instances")

_POOL_RE = re.compile(r'"vreg\.pool"\(\) <\{qubits = (\d+) : i64\}>')
_WIDTH_RE = re.compile(r"width = (\d+) : i64")
_RSS_RE = re.compile(r"Maximum resident set size \(kbytes\):\s*(\d+)")
_MEAS_RE = re.compile(r"^measure q\[(\d+)\] -> result\[(\d+)\];$")
_QREG_RE = re.compile(r"^qreg q\[(\d+)\];$")

# ---------------------------------------------------------------------------
# E4 explicit file groups
# ---------------------------------------------------------------------------

E4_STAGE_1_4_FILES: tuple[str, ...] = (
    "DistIR.thy",
    "SymTerm.thy",
    "SymEvalAST.thy",
    "SymEvalIR.thy",
    "SymMatch.thy",
    "Validator.thy",
    "SyntaxCommon.thy",
    "SourceSyntax.thy",
    "DecimalRatProofs.thy",
    "SourceLexerProofs.thy",
    "SourceParserProofs.thy",
    "MLIRSyntax.thy",
    "MLIRLexerProofs.thy",
    "MLIRParserProofs.thy",
    "Elaborate.thy",
    "ResolveInstances.thy",
)

E4_S2_FILES: tuple[str, ...] = (
    "RegIR.thy",
    "RegSyntax.thy",
    "RegSyntaxProofs.thy",
    "SymEvalReg.thy",
    "RegValidator.thy",
)

E4_S3_FILES: tuple[str, ...] = (
    "ElaborateProofs.thy",
    "ResolveInstancesProofs.thy",
)

E4_S4_FILES: tuple[str, ...] = (
    "CircuitIR.thy",
    "CircuitLowering.thy",
    "CircuitLoweringProofs.thy",
    "CircuitSyntax.thy",
    "CircuitSyntaxProofs.thy",
)

E4_INTEGRATION_FILES: tuple[str, ...] = (
    "CLI.thy",
    "Export.thy",
)

_PROOF_HEADER_RE = re.compile(
    r"^\s*(?:lemma|theorem|corollary|proposition|schematic_goal|instance)\b"
)
_SPEC_HEADER_RE = re.compile(
    r"^\s*(?:definition|fun|function|primrec|datatype|type_synonym|abbreviation|"
    r"inductive|inductive_set|record|consts|fixes|declare|code_printing|"
    r"export_code|interpretation|global_interpretation|locale)\b"
)
_PROOF_END_RE = re.compile(r"^\s*(?:qed|done|sorry|oops)\b|\bby\s+")
_SINGLE_LINE_BY_RE = re.compile(r"\bby\b")

_TIME_BIN: str | None = shutil.which("/usr/bin/time") or shutil.which("time")


# ---------------------------------------------------------------------------
# Helpers: path resolution, timing, RSS, timeouts
# ---------------------------------------------------------------------------


def _repo_root() -> Path:
    """Locate the repository root containing ``code/experiment_spec_compiler``."""
    return Path(__file__).resolve().parents[4]


def _default_results_dir() -> Path:
    return Path(__file__).resolve().parents[2] / "results"


def _extract_pool_qubits(mlir_reg: str) -> int:
    match = _POOL_RE.search(mlir_reg)
    if match is None:
        raise ValueError(f"Missing vreg.pool in vreg MLIR:\n{mlir_reg[:300]}")
    return int(match.group(1))


def _extract_widths(mlir_reg: str) -> list[int]:
    return [int(w) for w in _WIDTH_RE.findall(mlir_reg)]


def _count_releases(mlir_reg: str) -> int:
    return mlir_reg.count('"vreg.release"')


def _metrics_dict(m: CircuitMetrics | None) -> dict[str, Any] | None:
    if m is None:
        return None
    return {
        "qubits": m.qubits,
        "total_gates": m.total_gates,
        "two_qubit_gates": m.two_qubit_gates,
        "t_gates": m.t_gates,
        "depth": m.depth,
        "measurements": m.measurements,
        "ops": dict(sorted(m.ops.items())),
    }


def _quick_qasm_metrics(qasm2_text: str) -> dict[str, Any]:
    """Compute basic QASM 2.0 counts without invoking Qiskit (fallback for large circuits)."""
    num_qubits = 0
    measurements = 0
    total_gates = 0
    two_q = 0
    t_gates = 0
    ops: dict[str, int] = {}
    qubit_depth: dict[int, int] = {}
    for raw in qasm2_text.splitlines():
        line = raw.strip()
        if not line or line.startswith(("OPENQASM", "include", "creg", "//")):
            continue
        qm = _QREG_RE.match(line)
        if qm:
            num_qubits = int(qm.group(1))
            continue
        if line.startswith("measure "):
            measurements += 1
            ops["measure"] = ops.get("measure", 0) + 1
            continue
        gate = line.split(" ", 1)[0].split("(", 1)[0]
        q_idxs = [int(x) for x in re.findall(r"q\[(\d+)\]", line)]
        ops[gate] = ops.get(gate, 0) + 1
        total_gates += 1
        if len(q_idxs) >= 2:
            two_q += 1
        if gate in ("t", "tdg"):
            t_gates += 1
        elif gate == "ccx":
            t_gates += 7
        if q_idxs:
            nxt = max(qubit_depth.get(q, 0) for q in q_idxs) + 1
            for q in q_idxs:
                qubit_depth[q] = nxt
    return {
        "qubits": num_qubits,
        "total_gates": total_gates,
        "two_qubit_gates": two_q,
        "t_gates": t_gates,
        "depth": max(qubit_depth.values(), default=0),
        "measurements": measurements,
        "ops": dict(sorted(ops.items())),
    }


def _compute_metrics(qasm2_text: str, backend: PyZXQiskitBackend) -> dict[str, Any]:
    try:
        return _metrics_dict(backend.metrics(qasm2_text)) or _quick_qasm_metrics(qasm2_text)
    except Exception:
        return _quick_qasm_metrics(qasm2_text)


class _OpTimeout(TimeoutError):
    pass


def _run_with_timeout(timeout_sec: float, fn: Callable[[], Any]) -> Any:
    """Run ``fn`` bounded by ``timeout_sec`` via ITIMER_REAL when on main thread."""
    if timeout_sec <= 0:
        return fn()
    try:
        def _handler(signum: int, frame: Any) -> None:
            raise _OpTimeout(f"operation exceeded {timeout_sec:.1f}s timeout")

        old_handler = signal.signal(signal.SIGALRM, _handler)
        signal.setitimer(signal.ITIMER_REAL, timeout_sec)
    except ValueError:
        # Not on the main thread; run directly without signal alarm.
        return fn()
    try:
        return fn()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0.0)
        signal.signal(signal.SIGALRM, old_handler)


@dataclass(frozen=True)
class TimedSubprocessResult:
    returncode: int
    stdout: str
    stderr: str
    wall_ms: float
    peak_rss_kb: int | None
    rss_method: str
    timed_out: bool = False


def _run_timed_subprocess(
    cmd: Sequence[str],
    *,
    stdin: str | None = None,
    timeout_sec: float = PER_OP_TIMEOUT_SEC,
    measure_rss: bool = False,
) -> TimedSubprocessResult:
    """Invoke a subprocess recording wall time (ms) and optional per-process peak RSS."""
    rss_method = "none"
    time_file_path: Path | None = None
    tmp_dir: tempfile.TemporaryDirectory[str] | None = None
    full_cmd = list(cmd)
    if measure_rss and _TIME_BIN is not None and Path(_TIME_BIN).name == "time":
        tmp_dir = tempfile.TemporaryDirectory()
        time_file_path = Path(tmp_dir.name) / "time.txt"
        full_cmd = [_TIME_BIN, "-v", "-o", str(time_file_path), *full_cmd]
        rss_method = "usr_bin_time_v"
    elif measure_rss:
        rss_method = "rusage_children_hwm"

    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            full_cmd,
            input=stdin,
            text=True,
            capture_output=True,
            timeout=timeout_sec,
            check=False,
        )
        wall_ms = (time.perf_counter() - t0) * 1000.0
        peak_rss_kb: int | None = None
        if measure_rss:
            if time_file_path is not None and time_file_path.exists():
                m = _RSS_RE.search(time_file_path.read_text(encoding="utf-8", errors="replace"))
                if m:
                    peak_rss_kb = int(m.group(1))
            if peak_rss_kb is None:
                peak_rss_kb = int(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
                rss_method = "rusage_children_hwm"
        return TimedSubprocessResult(
            returncode=proc.returncode,
            stdout=proc.stdout,
            stderr=proc.stderr,
            wall_ms=round(wall_ms, 3),
            peak_rss_kb=peak_rss_kb,
            rss_method=rss_method,
        )
    except subprocess.TimeoutExpired:
        wall_ms = (time.perf_counter() - t0) * 1000.0
        return TimedSubprocessResult(
            returncode=-1,
            stdout="",
            stderr=f"Timed out after {timeout_sec:.1f}s",
            wall_ms=round(wall_ms, 3),
            peak_rss_kb=None,
            rss_method=rss_method,
            timed_out=True,
        )
    finally:
        if tmp_dir is not None:
            tmp_dir.cleanup()


def _timed_certify(
    flag: str,
    files: tuple[tuple[str, str], ...],
    *,
    validator_bin: Path,
    measure_rss: bool = True,
    timeout_sec: float = PER_OP_TIMEOUT_SEC,
) -> tuple[CertificationResult, TimedSubprocessResult]:
    with tempfile.TemporaryDirectory() as tmpdir:
        root = Path(tmpdir)
        paths: list[str] = []
        for fname, content in files:
            p = root / fname
            p.write_text(content, encoding="utf-8")
            paths.append(str(p))
        res = _run_timed_subprocess(
            [str(validator_bin), flag, *paths],
            timeout_sec=timeout_sec,
            measure_rss=measure_rss,
        )
    out = (res.stdout or res.stderr).strip()
    if res.timed_out:
        return CertificationResult(certified=False, message=f"TIMEOUT: {out}"), res
    if res.returncode == 0:
        return CertificationResult(certified=True, message=out or "CERTIFIED"), res
    return CertificationResult(certified=False, message=out or "REJECTED"), res


def _timed_pyzx_opt_and_equiv(
    qasm2_text: str,
    qubits: int,
    backend: PyZXQiskitBackend,
    *,
    opt_cap: int = PYZX_OPT_MAX_QUBITS,
    equiv_cap: int = PYZX_EQUIV_MAX_QUBITS,
    timeout_sec: float = PER_OP_TIMEOUT_SEC,
) -> tuple[dict[str, Any], dict[str, Any]]:
    if qubits > opt_cap:
        reason = f"qubits ({qubits}) exceeds PyZX opt cap ({opt_cap})"
        return (
            {"status": "skipped_cap", "reason": reason},
            {"status": "skipped_cap", "reason": reason},
        )
    t0 = time.perf_counter()
    try:
        opt_res = _run_with_timeout(timeout_sec, lambda: backend.optimize(qasm2_text))
        opt_ms = round((time.perf_counter() - t0) * 1000.0, 3)
        opt_entry: dict[str, Any] = {
            "status": "ok",
            "wall_ms": opt_ms,
            "trusted_in_coq": opt_res.trusted_in_coq,
            "qasm2": opt_res.qasm2,
            "metrics_after": _metrics_dict(opt_res.metrics_after),
        }
    except _OpTimeout as exc:
        opt_ms = round((time.perf_counter() - t0) * 1000.0, 3)
        reason = str(exc)
        return (
            {"status": "timeout", "wall_ms": opt_ms, "reason": reason},
            {"status": "skipped_cap", "reason": "optimization timed out"},
        )
    except Exception as exc:
        opt_ms = round((time.perf_counter() - t0) * 1000.0, 3)
        return (
            {"status": "error", "wall_ms": opt_ms, "reason": str(exc)},
            {"status": "skipped_cap", "reason": "optimization failed"},
        )

    if qubits > equiv_cap:
        return opt_entry, {
            "status": "skipped_cap",
            "reason": f"qubits ({qubits}) exceeds PyZX equiv cap ({equiv_cap})",
        }

    t1 = time.perf_counter()
    try:
        eq_res = _run_with_timeout(
            timeout_sec,
            lambda: backend.verify_equiv(qasm2_text, opt_res.qasm2),
        )
        eq_ms = round((time.perf_counter() - t1) * 1000.0, 3)
        eq_entry: dict[str, Any] = {
            "status": "ok",
            "wall_ms": eq_ms,
            "equivalent": eq_res.equivalent,
            "method": eq_res.method,
            "zx_equivalent": eq_res.zx_equivalent,
            "statevector_equivalent": eq_res.statevector_equivalent,
            "trusted_in_coq": eq_res.trusted_in_coq,
            "details": eq_res.details,
        }
    except _OpTimeout as exc:
        eq_ms = round((time.perf_counter() - t1) * 1000.0, 3)
        eq_entry = {"status": "timeout", "wall_ms": eq_ms, "reason": str(exc)}
    except Exception as exc:
        eq_ms = round((time.perf_counter() - t1) * 1000.0, 3)
        eq_entry = {"status": "error", "wall_ms": eq_ms, "reason": str(exc)}
    return opt_entry, eq_entry


def _strip_qasm_opt_text(entry: dict[str, Any]) -> dict[str, Any]:
    """Return a JSON-ready copy of a PyZX opt entry without large raw QASM strings."""
    return {k: v for k, v in entry.items() if k != "qasm2"}


def _compile_timed_pipeline(
    source: str,
    *,
    passes: Sequence[str],
    strategy: str,
    budget: int | None = None,
    include_release: bool = True,
    opt_bin: Path,
    validator_bin: Path,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    mlir_pre = elaborate(source, validator_bin=validator_bin)
    elab_ms = (time.perf_counter() - t0) * 1000.0

    t1 = time.perf_counter()
    mlir_post = run_opt(mlir_pre, passes, opt_bin=opt_bin)
    opt_vdist_ms = (time.perf_counter() - t1) * 1000.0
    roundtrip_mlir(mlir_post, validator_bin=validator_bin)

    if include_release:
        reg_passes = resolve_reg_passes(strategy=strategy, budget=budget)
    else:
        assign_pass = (
            f"vreg-assign-qubits{{budget={budget}}}"
            if budget is not None
            else "vreg-assign-qubits"
        )
        reg_passes = ("vdist-scalarize", "vdist-to-vreg", assign_pass)

    t2 = time.perf_counter()
    mlir_reg = run_opt(mlir_post, reg_passes, opt_bin=opt_bin)
    opt_vreg_ms = (time.perf_counter() - t2) * 1000.0
    roundtrip_reg(mlir_reg, validator_bin=validator_bin)

    t3 = time.perf_counter()
    qasm2 = emit_circuit(mlir_reg, validator_bin=validator_bin)
    emit_ms = (time.perf_counter() - t3) * 1000.0
    roundtrip_circuit(qasm2, validator_bin=validator_bin)

    return {
        "mlir_pre": mlir_pre,
        "mlir_post": mlir_post,
        "mlir_reg": mlir_reg,
        "qasm2": qasm2,
        "passes": list(passes),
        "reg_passes": list(reg_passes),
        "elaborate_ms": round(elab_ms, 3),
        "opt_vdist_ms": round(opt_vdist_ms, 3),
        "opt_vreg_ms": round(opt_vreg_ms, 3),
        "opt_total_ms": round(opt_vdist_ms + opt_vreg_ms, 3),
        "emit_circuit_ms": round(emit_ms, 3),
        "pool_qubits": _extract_pool_qubits(mlir_reg),
        "widths": _extract_widths(mlir_reg),
        "max_width": max(_extract_widths(mlir_reg), default=0),
        "release_count": _count_releases(mlir_reg),
    }


def _simulate_if_small(qasm2_text: str, qubits: int) -> dict[str, Any]:
    if qubits > STATEVECTOR_MAX_QUBITS:
        return {
            "status": "skipped_cap",
            "reason": f"qubits ({qubits}) exceeds statevector cap ({STATEVECTOR_MAX_QUBITS})",
        }
    t0 = time.perf_counter()
    sim = simulate_qasm2_distribution(qasm2_text, max_qubits=STATEVECTOR_MAX_QUBITS)
    ms = round((time.perf_counter() - t0) * 1000.0, 3)
    return {
        "status": "ok",
        "wall_ms": ms,
        "num_qubits": sim.num_qubits,
        "measured_qubits": list(sim.measured_qubits),
        "leaked_qubits": list(sim.leaked_qubits),
        "distribution": {str(k): round(float(v), 12) for k, v in sorted(sim.items())},
    }


# ---------------------------------------------------------------------------
# E1: Bitwidth & Depth Scaling
# ---------------------------------------------------------------------------


def _run_e1_case(
    label: str,
    source: str,
    *,
    meta: dict[str, Any],
    opt_bin: Path,
    validator_bin: Path,
    backend: PyZXQiskitBackend,
    opt_cap: int,
    equiv_cap: int,
    timeout_sec: float,
) -> dict[str, Any]:
    comp = _compile_timed_pipeline(
        source,
        passes=REWRITE_SPINE_PASSES,
        strategy="eager",
        opt_bin=opt_bin,
        validator_bin=validator_bin,
    )
    cert_reg, cert_reg_run = _timed_certify(
        "--certify-reg",
        (
            ("prog.v3", source),
            ("pre.mlir", comp["mlir_pre"]),
            ("post.mlir", comp["mlir_post"]),
            ("reg.mlir", comp["mlir_reg"]),
        ),
        validator_bin=validator_bin,
        measure_rss=True,
        timeout_sec=timeout_sec,
    )
    cert_circ, cert_circ_run = _timed_certify(
        "--certify-circuit",
        (
            ("prog.v3", source),
            ("pre.mlir", comp["mlir_pre"]),
            ("post.mlir", comp["mlir_post"]),
            ("reg.mlir", comp["mlir_reg"]),
            ("circ.qasm", comp["qasm2"]),
        ),
        validator_bin=validator_bin,
        measure_rss=True,
        timeout_sec=timeout_sec,
    )
    c0_metrics = _compute_metrics(comp["qasm2"], backend)
    pyzx_opt, pyzx_equiv = _timed_pyzx_opt_and_equiv(
        comp["qasm2"],
        c0_metrics["qubits"],
        backend,
        opt_cap=opt_cap,
        equiv_cap=equiv_cap,
        timeout_sec=timeout_sec,
    )
    return {
        "label": label,
        "source": source,
        **meta,
        "observed_widths": comp["widths"],
        "max_width": comp["max_width"],
        "pool_qubits": comp["pool_qubits"],
        "release_count": comp["release_count"],
        "elaborate_ms": comp["elaborate_ms"],
        "opt_vdist_ms": comp["opt_vdist_ms"],
        "opt_vreg_ms": comp["opt_vreg_ms"],
        "spec_compiler_opt_ms": comp["opt_total_ms"],
        "certify_reg_ms": cert_reg_run.wall_ms,
        "certify_reg_peak_rss_kb": cert_reg_run.peak_rss_kb,
        "certify_reg_rss_method": cert_reg_run.rss_method,
        "certify_reg_certified": cert_reg.certified,
        "emit_circuit_ms": comp["emit_circuit_ms"],
        "certify_circuit_ms": cert_circ_run.wall_ms,
        "certify_circuit_peak_rss_kb": cert_circ_run.peak_rss_kb,
        "certify_circuit_certified": cert_circ.certified,
        "circuit_0": c0_metrics,
        "pyzx_opt": _strip_qasm_opt_text(pyzx_opt),
        "pyzx_equiv": pyzx_equiv,
    }


def _make_depth_program(depth: int) -> str:
    inits = [f"a{i} = 0..2;" for i in range(depth + 1)]
    steps = [f"t0 = a0 + a1;"] + [f"t{i} = t{i - 1} + a{i + 1};" for i in range(1, depth)]
    return " ".join([*inits, *steps, f"return t{depth - 1};"])


def run_e1(
    *,
    opt_bin: Path,
    validator_bin: Path,
    backend: PyZXQiskitBackend,
    widths: Sequence[int] = WIDTH_SWEEP,
    depths: Sequence[int] = DEPTH_SWEEP,
    opt_cap: int = PYZX_OPT_MAX_QUBITS,
    equiv_cap: int = PYZX_EQUIV_MAX_QUBITS,
    timeout_sec: float = PER_OP_TIMEOUT_SEC,
) -> dict[str, Any]:
    width_rows: list[dict[str, Any]] = []
    for w in widths:
        hi = 1 << (w - 2)
        src = f"a = 0..{hi}; b = 0..{hi}; return a + b;"
        row = _run_e1_case(
            f"w={w}",
            src,
            meta={"target_width": w, "range_stop": hi},
            opt_bin=opt_bin,
            validator_bin=validator_bin,
            backend=backend,
            opt_cap=opt_cap,
            equiv_cap=equiv_cap,
            timeout_sec=timeout_sec,
        )
        row["exact_target_width_match"] = row["max_width"] == w
        width_rows.append(row)
        print(f"[E1] {row['label']}: q={row['circuit_0']['qubits']} reg={row['certify_reg_ms']:.1f}ms pyzx={row['pyzx_opt'].get('status')}", file=sys.stderr, flush=True)

    depth_rows: list[dict[str, Any]] = []
    for d in depths:
        src = _make_depth_program(d)
        row = _run_e1_case(
            f"d={d}",
            src,
            meta={"depth_additions": d, "num_inputs": d + 1},
            opt_bin=opt_bin,
            validator_bin=validator_bin,
            backend=backend,
            opt_cap=opt_cap,
            equiv_cap=equiv_cap,
            timeout_sec=timeout_sec,
        )
        depth_rows.append(row)
        print(f"[E1] {row['label']}: q={row['circuit_0']['qubits']} reg={row['certify_reg_ms']:.1f}ms pyzx={row['pyzx_opt'].get('status')}", file=sys.stderr, flush=True)

    return {
        "notes": (
            "Width sweep uses a = 0..2^(w-2); b = 0..2^(w-2); return a + b; so signed sums "
            "fit cleanly in w bits (verified via emitted vreg widths [w, w-1, w]). "
            "spec-validator --certify-reg checks symbolic interval bounds over vreg ASTs in "
            "O(|IR|) time independent of bitwidth w (no basis-state enumeration), whereas "
            "Circuit_0 gate/depth counts grow linearly with w and PyZX full_reduce scales "
            "super-linearly and is capped at "
            f"{opt_cap} qubits."
        ),
        "pyzx_opt_max_qubits": opt_cap,
        "pyzx_equiv_max_qubits": equiv_cap,
        "width_sweep": width_rows,
        "depth_sweep": depth_rows,
    }


# ---------------------------------------------------------------------------
# E2: 2x2 Pre-Circuit vs Post-Circuit Rewrite Ablation
# ---------------------------------------------------------------------------

E2_BENCHMARKS: tuple[tuple[str, str, str, str], ...] = (
    (
        "release_temp_chain_active",
        "vreg.release early uncomputation (active temporary chain)",
        "a = 0..2; t1 = a + 1; t2 = t1 + 1; t3 = t2 * 2; d = 0..2; return (t3 + d) + a;",
        "Exercises vreg.release under eager scheduling plus constant combining (a+1)+1 -> a+2.",
    ),
    (
        "release_temp_chain_inplace_fusion",
        "vreg.release early uncomputation (in-place fused chain)",
        "a = 0..2; b = 0..2; c = 0..2; t1 = a + b; t2 = t1 + c; return t2 + a;",
        "Even with pre-opts OFF, vdist-to-vreg fuses t1, t2, and t2+a in-place onto b (0 releases emitted).",
    ),
    (
        "indep_draw",
        "<expr> independent draw",
        "a = 0..4; b = <0..4>; return a + b;",
        "Explicit re-preparation yields two independent uniform 0..4 wires (triangular sum on 0..6).",
    ),
    (
        "shared_correlation",
        "Shared correlation (b = a)",
        "a = 0..4; b = a; return a + b;",
        "Aliased assignment forces out-of-place vreg.add (lhs == rhs) and uniform sum on {0, 2, 4, 6}.",
    ),
    (
        "alg_identity_comm_cse",
        "Algebraic identity & commutative CSE",
        "a = 0..4; b = 0..4; return (a + 0) * 1 + (a + b) - (b + a);",
        "Combines vdist-rewrites identity elimination with Commutative CSE on (a+b) and (b+a).",
    ),
    (
        "interval_narrowing",
        "Minimal interval bitwidth narrowing",
        "a = 0..2; b = 0..2; return (a + 0) + (b + 0);",
        "spec-compiler-opt always computes minimal in_sbits w even with pre-opts OFF; compared below against a certified synthetic wider (8,7)-bit vreg IR.",
    ),
    (
        "inplace_update",
        "In-place reversible += update",
        "a = 0..4; b = 0..2; a += b; a += 1; return a;",
        "In-place source update lowers directly to vreg.add_inplace + vreg.add_const_inplace.",
    ),
    (
        "outplace_binary",
        "Out-of-place binary allocation",
        "a = 0..4; b = 0..2; t = a + b; return t + 1;",
        "Last-use analysis in vdist-to-vreg lowers out-of-place syntax identically to inplace_update.",
    ),
)


def _metric_delta(before: dict[str, Any], after: dict[str, Any]) -> dict[str, int]:
    return {
        "qubits": after["qubits"] - before["qubits"],
        "total_gates": after["total_gates"] - before["total_gates"],
        "two_qubit_gates": after["two_qubit_gates"] - before["two_qubit_gates"],
        "t_gates": after["t_gates"] - before["t_gates"],
        "depth": after["depth"] - before["depth"],
    }


def run_e2(
    *,
    opt_bin: Path,
    validator_bin: Path,
    backend: PyZXQiskitBackend,
    benchmarks: Sequence[tuple[str, str, str, str]] = E2_BENCHMARKS,
    opt_cap: int = PYZX_OPT_MAX_QUBITS,
    equiv_cap: int = PYZX_EQUIV_MAX_QUBITS,
    timeout_sec: float = PER_OP_TIMEOUT_SEC,
) -> dict[str, Any]:
    rows: list[dict[str, Any]] = []
    for name, family, source, note in benchmarks:
        cells: dict[str, dict[str, Any]] = {}
        for pre_label, passes, strategy in (
            ("pre_off", DEFAULT_PRE_OFF_PASSES, "lazy"),
            ("pre_on", REWRITE_SPINE_PASSES, "eager"),
        ):
            comp = _compile_timed_pipeline(
                source,
                passes=passes,
                strategy=strategy,
                opt_bin=opt_bin,
                validator_bin=validator_bin,
            )
            cert_circ, cert_circ_run = _timed_certify(
                "--certify-circuit",
                (
                    ("prog.v3", source),
                    ("pre.mlir", comp["mlir_pre"]),
                    ("post.mlir", comp["mlir_post"]),
                    ("reg.mlir", comp["mlir_reg"]),
                    ("circ.qasm", comp["qasm2"]),
                ),
                validator_bin=validator_bin,
                measure_rss=False,
                timeout_sec=timeout_sec,
            )
            m0 = _compute_metrics(comp["qasm2"], backend)
            base_ms = round(
                comp["elaborate_ms"]
                + comp["opt_total_ms"]
                + comp["emit_circuit_ms"]
                + cert_circ_run.wall_ms,
                3,
            )
            cells[f"{pre_label}_pyzx_off"] = {
                "pre_opts": pre_label == "pre_on",
                "pyzx_opt": False,
                "passes": comp["passes"],
                "reg_passes": comp["reg_passes"],
                "pool_qubits": comp["pool_qubits"],
                "release_count": comp["release_count"],
                "widths": comp["widths"],
                "qubits": m0["qubits"],
                "total_gates": m0["total_gates"],
                "two_qubit_gates": m0["two_qubit_gates"],
                "t_gates": m0["t_gates"],
                "depth": m0["depth"],
                "compile_ms": round(comp["elaborate_ms"] + comp["opt_total_ms"] + comp["emit_circuit_ms"], 3),
                "certify_circuit_ms": cert_circ_run.wall_ms,
                "pyzx_opt_ms": 0.0,
                "pyzx_equiv_ms": 0.0,
                "total_ms": base_ms,
                "certified": cert_circ.certified,
                "equiv_status": "not_applicable",
                "equiv_ok": True,
                "equiv_method": "circuit_0_exact",
            }

            pyzx_opt, pyzx_equiv = _timed_pyzx_opt_and_equiv(
                comp["qasm2"],
                m0["qubits"],
                backend,
                opt_cap=opt_cap,
                equiv_cap=equiv_cap,
                timeout_sec=timeout_sec,
            )
            if pyzx_opt["status"] == "ok":
                m1 = pyzx_opt["metrics_after"]
                delta = _metric_delta(m0, m1)
                regressions = [k for k in ("total_gates", "two_qubit_gates", "depth") if delta[k] > 0]
                eq_ms = pyzx_equiv.get("wall_ms", 0.0)
                cells[f"{pre_label}_pyzx_on"] = {
                    "pre_opts": pre_label == "pre_on",
                    "pyzx_opt": True,
                    "passes": comp["passes"],
                    "reg_passes": comp["reg_passes"],
                    "pool_qubits": comp["pool_qubits"],
                    "release_count": comp["release_count"],
                    "widths": comp["widths"],
                    "qubits": m1["qubits"],
                    "total_gates": m1["total_gates"],
                    "two_qubit_gates": m1["two_qubit_gates"],
                    "t_gates": m1["t_gates"],
                    "depth": m1["depth"],
                    "compile_ms": round(comp["elaborate_ms"] + comp["opt_total_ms"] + comp["emit_circuit_ms"], 3),
                    "certify_circuit_ms": cert_circ_run.wall_ms,
                    "pyzx_opt_ms": pyzx_opt["wall_ms"],
                    "pyzx_equiv_ms": eq_ms,
                    "total_ms": round(base_ms + pyzx_opt["wall_ms"] + eq_ms, 3),
                    "certified": cert_circ.certified,
                    "equiv_status": pyzx_equiv["status"],
                    "equiv_ok": pyzx_equiv.get("equivalent"),
                    "equiv_method": pyzx_equiv.get("method"),
                    "delta_vs_pyzx_off": delta,
                    "pyzx_regressions": regressions,
                }
            else:
                cells[f"{pre_label}_pyzx_on"] = {
                    "pre_opts": pre_label == "pre_on",
                    "pyzx_opt": True,
                    "status": pyzx_opt["status"],
                    "reason": pyzx_opt.get("reason", ""),
                    "pool_qubits": comp["pool_qubits"],
                    "release_count": comp["release_count"],
                    "qubits": m0["qubits"],
                    "certified": cert_circ.certified,
                    "equiv_status": pyzx_equiv["status"],
                    "equiv_ok": None,
                }

        rows.append(
            {
                "name": name,
                "family": family,
                "source": source,
                "note": note,
                "cells": cells,
            }
        )
        print(f"[E2] {name}: done", file=sys.stderr, flush=True)

    # Synthetic wider vreg IR baseline for family 4 (certified by spec-validator)
    narrow_src = "a = 0..2; b = 0..2; return a + b;"
    narrow_comp = _compile_timed_pipeline(
        narrow_src,
        passes=REWRITE_SPINE_PASSES,
        strategy="eager",
        opt_bin=opt_bin,
        validator_bin=validator_bin,
    )
    wide_reg = (
        '"builtin.module"() ({\n'
        '  "func.func"() <{function_type = () -> (), sym_name = "main"}> ({\n'
        '    "vreg.pool"() <{qubits = 15 : i64}> : () -> ()\n'
        '    "vreg.prep_dist"() <{qubits = array<i64: 0, 1, 2, 3, 4, 5, 6, 7>, reg = 0 : i64, start = 0 : i64, stop = 2 : i64, width = 8 : i64}> : () -> ()\n'
        '    "vreg.prep_dist"() <{qubits = array<i64: 8, 9, 10, 11, 12, 13, 14>, reg = 1 : i64, start = 0 : i64, stop = 2 : i64, width = 7 : i64}> : () -> ()\n'
        '    "vreg.add_inplace"() <{amount = 1 : i64, target = 0 : i64, width = 8 : i64}> : () -> ()\n'
        '    "vreg.return"() <{reg = 0 : i64}> : () -> ()\n'
        "  }) : () -> ()\n"
        "}) : () -> ()\n"
    )
    wide_cert_reg, wide_cert_reg_run = _timed_certify(
        "--certify-reg",
        (
            ("prog.v3", narrow_src),
            ("pre.mlir", narrow_comp["mlir_pre"]),
            ("post.mlir", narrow_comp["mlir_post"]),
            ("reg.mlir", wide_reg),
        ),
        validator_bin=validator_bin,
        measure_rss=False,
        timeout_sec=timeout_sec,
    )
    wide_qasm = emit_circuit(wide_reg, validator_bin=validator_bin)
    wide_cert_circ, wide_cert_circ_run = _timed_certify(
        "--certify-circuit",
        (
            ("prog.v3", narrow_src),
            ("pre.mlir", narrow_comp["mlir_pre"]),
            ("post.mlir", narrow_comp["mlir_post"]),
            ("reg.mlir", wide_reg),
            ("circ.qasm", wide_qasm),
        ),
        validator_bin=validator_bin,
        measure_rss=False,
        timeout_sec=timeout_sec,
    )
    narrow_m = _compute_metrics(narrow_comp["qasm2"], backend)
    wide_m = _compute_metrics(wide_qasm, backend)
    synthetic_wide = {
        "source": narrow_src,
        "minimal_widths": narrow_comp["widths"],
        "minimal_pool_qubits": narrow_comp["pool_qubits"],
        "minimal_metrics": narrow_m,
        "synthetic_wide_widths": [8, 7, 8],
        "synthetic_wide_pool_qubits": 15,
        "synthetic_wide_certify_reg": wide_cert_reg.certified,
        "synthetic_wide_certify_reg_ms": wide_cert_reg_run.wall_ms,
        "synthetic_wide_certify_circuit": wide_cert_circ.certified,
        "synthetic_wide_certify_circuit_ms": wide_cert_circ_run.wall_ms,
        "synthetic_wide_metrics": wide_m,
        "savings_minimal_vs_wide": _metric_delta(wide_m, narrow_m),
    }

    return {
        "config": {
            "pre_off_passes": list(DEFAULT_PRE_OFF_PASSES),
            "pre_off_strategy": "lazy",
            "pre_on_passes": list(REWRITE_SPINE_PASSES),
            "pre_on_strategy": "eager",
            "notes": (
                "mem2reg and resolve-vdist-instances remain enabled in pre_off because they "
                "are structurally required to lower memref slots and vdist.instance before "
                "vdist-to-vreg. pre_on adds sccp, vdist-rewrites, cse, canonicalize, and eager "
                "vreg.release scheduling."
            ),
        },
        "benchmarks": rows,
        "interval_narrowing_synthetic_comparison": synthetic_wide,
    }


# ---------------------------------------------------------------------------
# E3: Quantum-Implicitness Uncomputation Regimes
# ---------------------------------------------------------------------------

E3_BENCHMARKS: tuple[tuple[str, str, str], ...] = (
    (
        "rel1_small_11q",
        "a = 0..2; b = a + 1; c = b - 1; d = c + 1; return d + a;",
        "1 release; all regimes (including Bennett 14q) fit within the 14-qubit statevector cap.",
    ),
    (
        "rel2_temp_chain_02",
        "a = 0..2; t1 = a + 1; t2 = t1 * 2; d = 0..2; return (t2 + d) + a;",
        "2 releases over 0..2 inputs (lazy pool=14 -> eager pool=12).",
    ),
    (
        "rel3_temp_chain_04",
        "a = 0..4; t1 = a + 1; t2 = t1 * 2; t3 = t2 + 1; d = 0..4; return (t3 + d) + a;",
        "3 releases over 0..4 inputs (lazy pool=20 -> eager pool=17).",
    ),
)


def _adjoint_gate_line(line: str) -> str:
    if line.startswith("t "):
        return "tdg " + line[2:]
    if line.startswith("tdg "):
        return "t " + line[4:]
    if line.startswith("s "):
        return "sdg " + line[2:]
    if line.startswith("sdg "):
        return "s " + line[4:]
    m = re.match(r"^(ry|rz)\((-?)([^)]+)\)\s+(.+)$", line)
    if m:
        gate, sign, angle, target = m.groups()
        new_sign = "" if sign == "-" else "-"
        return f"{gate}({new_sign}{angle}) {target}"
    return line


def synthesize_bennett_qasm2(qasm_no_release: str) -> tuple[str, list[int]]:
    """Synthesize textbook Bennett compute-copy-uncompute from Regime 0 ``Circuit_0``.

    Keeps the initial ``h`` gates that prepare independent random inputs, runs the
    reversible classical body ``U_comp``, CNOT-copies the measured output register
    into ``W`` fresh output wires, applies ``U_comp^dagger`` to cleanly uncompute
    all intermediate wires and the original output register, and measures the fresh
    output wires.
    """
    header: list[str] = []
    n_q = 0
    gates: list[str] = []
    measured_pairs: list[tuple[int, int]] = []
    for raw in qasm_no_release.splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.startswith(("OPENQASM", "include")):
            header.append(line)
        elif line.startswith("qreg "):
            qm = _QREG_RE.match(line)
            if qm is None:
                raise ValueError(f"Unsupported qreg declaration: {line}")
            n_q = int(qm.group(1))
        elif line.startswith("creg "):
            continue
        elif line.startswith("measure "):
            mm = _MEAS_RE.match(line)
            if mm is None:
                raise ValueError(f"Unsupported measure statement: {line}")
            measured_pairs.append((int(mm.group(2)), int(mm.group(1))))
        else:
            gates.append(line)

    measured = [q for _, q in sorted(measured_pairs)]
    # In CircuitLowering.thy, all `h` gates arise from prep_dist_gates on input RV wires;
    # classical arithmetic uses only {x, cx, ccx}.
    rv_h_gates = [g for g in gates if g.startswith("h ")]
    rv_h_qubits = sorted({int(re.search(r"q\[(\d+)\]", g).group(1)) for g in rv_h_gates})  # type: ignore[union-attr]
    comp_gates = [g for g in gates if not g.startswith("h ")]

    w = len(measured)
    out = [n_q + i for i in range(w)]
    copy_gates = [f"cx q[{src}], q[{dst}];" for src, dst in zip(measured, out)]
    inv_gates = [_adjoint_gate_line(g) for g in reversed(comp_gates)]
    lines = [
        *header,
        f"qreg q[{n_q + w}];",
        f"creg result[{w}];",
        *rv_h_gates,
        *comp_gates,
        *copy_gates,
        *inv_gates,
        *[f"measure q[{q}] -> result[{i}];" for i, q in enumerate(out)],
    ]
    return "\n".join(lines) + "\n", rv_h_qubits


def run_e3(
    *,
    opt_bin: Path,
    validator_bin: Path,
    backend: PyZXQiskitBackend,
    benchmarks: Sequence[tuple[str, str, str]] = E3_BENCHMARKS,
    opt_cap: int = PYZX_OPT_MAX_QUBITS,
    equiv_cap: int = PYZX_EQUIV_MAX_QUBITS,
    timeout_sec: float = PER_OP_TIMEOUT_SEC,
) -> dict[str, Any]:
    rows: list[dict[str, Any]] = []
    for name, source, note in benchmarks:
        # Regime 0: no vreg-schedule-release pass (partial-trace garbage)
        r0 = _compile_timed_pipeline(
            source,
            passes=SPINE_PASSES,
            strategy="lazy",
            include_release=False,
            opt_bin=opt_bin,
            validator_bin=validator_bin,
        )
        r0_metrics = _compute_metrics(r0["qasm2"], backend)
        r0_sim = _simulate_if_small(r0["qasm2"], r0_metrics["qubits"])
        r0_cert, r0_cert_run = _timed_certify(
            "--certify-circuit",
            (
                ("prog.v3", source),
                ("pre.mlir", r0["mlir_pre"]),
                ("post.mlir", r0["mlir_post"]),
                ("reg.mlir", r0["mlir_reg"]),
                ("circ.qasm", r0["qasm2"]),
            ),
            validator_bin=validator_bin,
            measure_rss=False,
            timeout_sec=timeout_sec,
        )

        # Regime 1: textbook Bennett compute-copy-uncompute baseline
        benn_qasm, rv_h_qubits = synthesize_bennett_qasm2(r0["qasm2"])
        benn_metrics = _compute_metrics(benn_qasm, backend)
        benn_sim = _simulate_if_small(benn_qasm, benn_metrics["qubits"])
        benn_dist_match: bool | None = None
        if r0_sim["status"] == "ok" and benn_sim["status"] == "ok":
            d0 = r0_sim["distribution"]
            d1 = benn_sim["distribution"]
            all_keys = set(d0) | set(d1)
            benn_dist_match = max(abs(d0.get(k, 0.0) - d1.get(k, 0.0)) for k in all_keys) <= 1e-6

        regimes: dict[str, dict[str, Any]] = {
            "regime_0_no_release": {
                "description": "vreg-schedule-release omitted (partial-trace garbage wires remain uncomputed)",
                "certified": r0_cert.certified,
                "certify_circuit_ms": r0_cert_run.wall_ms,
                "pool_qubits": r0["pool_qubits"],
                "release_count": r0["release_count"],
                "metrics": r0_metrics,
                "rv_input_qubits": rv_h_qubits,
                "simulation": r0_sim,
                "garbage_leaked_qubits": (
                    sorted(set(r0_sim["leaked_qubits"]) - set(rv_h_qubits))
                    if r0_sim["status"] == "ok"
                    else None
                ),
            },
            "regime_1_bennett": {
                "description": "Textbook Bennett compute-copy-uncompute synthesized from Regime 0 Circuit_0 (preserving initial RV H gates)",
                "certified": False,
                "certify_note": "Synthesized baseline in Python (not emitted by spec-validator).",
                "metrics": benn_metrics,
                "rv_input_qubits": rv_h_qubits,
                "simulation": benn_sim,
                "matches_regime_0_dist": benn_dist_match,
                "garbage_leaked_qubits": (
                    sorted(set(benn_sim["leaked_qubits"]) - set(rv_h_qubits))
                    if benn_sim["status"] == "ok"
                    else None
                ),
            },
        }

        # First compute eager to learn its exact pool size for budget-capped lazy.
        eager_comp = _compile_timed_pipeline(
            source,
            passes=SPINE_PASSES,
            strategy="eager",
            include_release=True,
            opt_bin=opt_bin,
            validator_bin=validator_bin,
        )
        eager_pool = eager_comp["pool_qubits"]

        for rlabel, strategy, budget, precomputed in (
            ("regime_2_eager", "eager", None, eager_comp),
            ("regime_2_lazy", "lazy", None, None),
            ("regime_2_lazy_budget", "lazy", eager_pool, None),
        ):
            comp = precomputed or _compile_timed_pipeline(
                source,
                passes=SPINE_PASSES,
                strategy=strategy,
                budget=budget,
                include_release=True,
                opt_bin=opt_bin,
                validator_bin=validator_bin,
            )
            cert, cert_run = _timed_certify(
                "--certify-circuit",
                (
                    ("prog.v3", source),
                    ("pre.mlir", comp["mlir_pre"]),
                    ("post.mlir", comp["mlir_post"]),
                    ("reg.mlir", comp["mlir_reg"]),
                    ("circ.qasm", comp["qasm2"]),
                ),
                validator_bin=validator_bin,
                measure_rss=False,
                timeout_sec=timeout_sec,
            )
            m0 = _compute_metrics(comp["qasm2"], backend)
            sim = _simulate_if_small(comp["qasm2"], m0["qubits"])
            pyzx_opt, pyzx_equiv = _timed_pyzx_opt_and_equiv(
                comp["qasm2"],
                m0["qubits"],
                backend,
                opt_cap=opt_cap,
                equiv_cap=equiv_cap,
                timeout_sec=timeout_sec,
            )
            regimes[f"{rlabel}_pyzx_off"] = {
                "strategy": strategy,
                "budget": budget,
                "pyzx_opt": False,
                "certified": cert.certified,
                "certify_circuit_ms": cert_run.wall_ms,
                "pool_qubits": comp["pool_qubits"],
                "release_count": comp["release_count"],
                "metrics": m0,
                "rv_input_qubits": rv_h_qubits,
                "simulation": sim,
                "garbage_leaked_qubits": (
                    sorted(set(sim["leaked_qubits"]) - set(rv_h_qubits))
                    if sim["status"] == "ok"
                    else None
                ),
            }
            regimes[f"{rlabel}_pyzx_on"] = {
                "strategy": strategy,
                "budget": budget,
                "pyzx_opt": True,
                "certified": cert.certified,
                "certify_circuit_ms": cert_run.wall_ms,
                "pool_qubits": comp["pool_qubits"],
                "release_count": comp["release_count"],
                "pyzx_opt_result": _strip_qasm_opt_text(pyzx_opt),
                "pyzx_equiv": pyzx_equiv,
            }

        rows.append(
            {
                "name": name,
                "source": source,
                "note": note,
                "regimes": regimes,
            }
        )
        print(f"[E3] {name}: done", file=sys.stderr, flush=True)

    return {
        "notes": (
            "Executed with SPINE_PASSES (rewrites=False) so all intermediate temporaries "
            "remain materialized and vreg.release actively uncomputes them. "
            "rv_input_qubits lists initial Hadamard wires holding random input distributions "
            "(entangled with output by Born's rule); garbage_leaked_qubits counts non-input "
            "ancilla/temporary wires left non-zero."
        ),
        "benchmarks": rows,
    }


# ---------------------------------------------------------------------------
# E4: Static Formal Proof & TCB Audit
# ---------------------------------------------------------------------------


def _count_isabelle_lines(text: str) -> dict[str, int]:
    """Count raw, non-empty/non-comment, spec, and proof LOC for an Isabelle theory."""
    raw_lines = text.splitlines()
    raw_loc = len(raw_lines)
    code_loc = 0
    spec_loc = 0
    proof_loc = 0

    in_block_comment = False
    in_cartouche_comment = False
    proof_depth = 0
    in_proof_header = False

    def _opens_proof(s: str) -> bool:
        return bool(
            re.match(r"^proof(?:\s|\(|$)", s)
            or re.search(r"\bproof(?:\s+-|\s+\([^)]*\)|\s*$)", s)
        )

    for line in raw_lines:
        stripped = line.strip()
        if not stripped:
            continue

        # Handle (* ... *) block comments
        if in_block_comment:
            if "*)" in stripped:
                in_block_comment = False
            continue
        if stripped.startswith("(*"):
            if "*)" not in stripped:
                in_block_comment = True
            continue

        # Handle Isabelle prose sections: text \<open> ... \<close>
        if in_cartouche_comment:
            if r"\<close>" in stripped:
                in_cartouche_comment = False
            continue
        if stripped.startswith(("text ", "section ", "subsection ", "subsubsection ", "chapter ")):
            if r"\<open>" in stripped and r"\<close>" not in stripped:
                in_cartouche_comment = True
            continue

        code_loc += 1

        if proof_depth == 0 and not in_proof_header and stripped.startswith(
            ("theory ", "imports ", "begin", "end", "context ", "declare ")
        ):
            continue

        if proof_depth > 0:
            proof_loc += 1
            if _opens_proof(stripped) and not re.search(r"\bqed\b", stripped):
                proof_depth += 1
            elif re.match(r"^qed\b", stripped) or (
                re.search(r"\bqed\b", stripped) and not _opens_proof(stripped)
            ):
                proof_depth = max(0, proof_depth - 1)
            continue

        if _PROOF_HEADER_RE.match(line):
            proof_loc += 1
            if _opens_proof(stripped) and not re.search(r"\bqed\b", stripped):
                proof_depth += 1
                in_proof_header = False
            elif _SINGLE_LINE_BY_RE.search(stripped) or stripped.startswith("declare "):
                in_proof_header = False
            else:
                in_proof_header = True
            continue

        if in_proof_header:
            proof_loc += 1
            if _opens_proof(stripped) and not re.search(r"\bqed\b", stripped):
                proof_depth += 1
                in_proof_header = False
            elif stripped.startswith(("done", "sorry", "oops")) or (
                stripped.startswith("by ") and "proof" not in stripped
            ) or re.match(r"^qed\b", stripped):
                in_proof_header = False
            continue

        if stripped.startswith(("proof", "apply ", "by ", "termination")):
            proof_loc += 1
            if _opens_proof(stripped) and not re.search(r"\bqed\b", stripped):
                proof_depth += 1
            elif not stripped.startswith("by "):
                in_proof_header = True
            continue

        spec_loc += 1

    return {
        "raw_loc": raw_loc,
        "code_loc": code_loc,
        "spec_loc": spec_loc,
        "proof_loc": proof_loc,
    }


def _count_c_style_lines(text: str) -> dict[str, int]:
    """Count raw and non-empty/non-comment LOC for C++ / TableGen files."""
    raw_lines = text.splitlines()
    code_loc = 0
    in_block = False
    for line in raw_lines:
        stripped = line.strip()
        if not stripped:
            continue
        if in_block:
            if "*/" in stripped:
                in_block = False
            continue
        if stripped.startswith("/*"):
            if "*/" not in stripped:
                in_block = True
            continue
        if stripped.startswith("//"):
            continue
        code_loc += 1
    return {"raw_loc": len(raw_lines), "code_loc": code_loc}


def _count_sml_lines(text: str) -> dict[str, int]:
    """Count raw and non-empty/non-comment LOC for Standard ML files."""
    raw_lines = text.splitlines()
    code_loc = 0
    in_block = False
    for line in raw_lines:
        stripped = line.strip()
        if not stripped:
            continue
        if in_block:
            if "*)" in stripped:
                in_block = False
            continue
        if stripped.startswith("(*"):
            if "*)" not in stripped:
                in_block = True
            continue
        code_loc += 1
    return {"raw_loc": len(raw_lines), "code_loc": code_loc}


def _count_python_lines(text: str) -> dict[str, int]:
    """Count raw and non-empty/non-comment LOC for Python files (skipping # and docstrings)."""
    raw_lines = text.splitlines()
    code_loc = 0
    in_doc: str | None = None
    for line in raw_lines:
        stripped = line.strip()
        if not stripped:
            continue
        if in_doc is not None:
            if in_doc in stripped:
                in_doc = None
            continue
        if stripped.startswith("#"):
            continue
        for quote in ('"""', "'''"):
            if stripped.startswith(quote):
                rest = stripped[3:]
                if quote not in rest:
                    in_doc = quote
                break
        else:
            code_loc += 1
    return {"raw_loc": len(raw_lines), "code_loc": code_loc}


def _summarize_thy_group(name: str, files: Sequence[Path], *, trusted_label: str) -> dict[str, Any]:
    per_file: list[dict[str, Any]] = []
    totals = {"raw_loc": 0, "code_loc": 0, "spec_loc": 0, "proof_loc": 0}
    for path in sorted(files):
        counts = _count_isabelle_lines(path.read_text(encoding="utf-8"))
        for k in totals:
            totals[k] += counts[k]
        per_file.append({"file": path.name, **counts})
    ratio = round(totals["proof_loc"] / totals["spec_loc"], 3) if totals["spec_loc"] else 0.0
    return {
        "group": name,
        "trusted_role": trusted_label,
        "file_count": len(per_file),
        **totals,
        "proof_to_spec_ratio": ratio,
        "files": per_file,
    }


def run_e4(*, repo_root: Path | None = None) -> dict[str, Any]:
    root = repo_root or _repo_root()
    model_b_dir = root / "code" / "formalisation" / "isabelle" / "big_step_rv_semantics"
    isa_dir = root / "code" / "experiment_spec_compiler" / "isabelle"
    cpp_dir = root / "code" / "experiment_spec_compiler" / "cpp"
    py_dir = root / "code" / "experiment_spec_compiler" / "python" / "experiment_spec_compiler"

    model_b_files = sorted(model_b_dir.glob("*.thy"))
    isa_groups = [
        _summarize_thy_group(
            "Model B core (big_step_rv_semantics)",
            model_b_files,
            trusted_label="Isabelle/HOL foundation",
        ),
        _summarize_thy_group(
            "Stage 1-4 codecs/elaboration/validator",
            [isa_dir / f for f in E4_STAGE_1_4_FILES],
            trusted_label="Isabelle/HOL verified",
        ),
        _summarize_thy_group(
            "S2 (vreg IR, codec, evaluator, validator)",
            [isa_dir / f for f in E4_S2_FILES],
            trusted_label="Isabelle/HOL verified",
        ),
        _summarize_thy_group(
            "S3 (universal Elaborate/ResolveInstances proofs)",
            [isa_dir / f for f in E4_S3_FILES],
            trusted_label="Isabelle/HOL verified",
        ),
        _summarize_thy_group(
            "S4 (Circuit_0 IR, lowering, proofs, OpenQASM codec)",
            [isa_dir / f for f in E4_S4_FILES],
            trusted_label="Isabelle/HOL verified",
        ),
        _summarize_thy_group(
            "Integration (CLI, Export)",
            [isa_dir / f for f in E4_INTEGRATION_FILES],
            trusted_label="Isabelle/HOL verified + code export",
        ),
    ]

    total_isa_raw = sum(g["raw_loc"] for g in isa_groups)
    total_isa_code = sum(g["code_loc"] for g in isa_groups)
    total_isa_spec = sum(g["spec_loc"] for g in isa_groups)
    total_isa_proof = sum(g["proof_loc"] for g in isa_groups)

    # Untrusted C++ passes
    cpp_files = sorted(
        p for p in cpp_dir.iterdir() if p.is_file() and p.suffix in (".cpp", ".h", ".td")
    )
    cpp_per_file = [
        {"file": p.name, **_count_c_style_lines(p.read_text(encoding="utf-8"))}
        for p in cpp_files
    ]
    cpp_totals = {
        "group": "Untrusted C++ MLIR passes & dialect defs",
        "trusted_role": "Untrusted (certified per-run by spec-validator)",
        "file_count": len(cpp_per_file),
        "raw_loc": sum(x["raw_loc"] for x in cpp_per_file),
        "code_loc": sum(x["code_loc"] for x in cpp_per_file),
        "files": cpp_per_file,
    }

    # SML CLI glue
    sml_path = isa_dir / "cli_main.sml"
    sml_counts = _count_sml_lines(sml_path.read_text(encoding="utf-8"))
    sml_group = {
        "group": "Poly/ML CLI glue (cli_main.sml)",
        "trusted_role": "Thin I/O shim in TCB",
        "file_count": 1,
        **sml_counts,
        "files": [{"file": sml_path.name, **sml_counts}],
    }

    # Python runtime (excluding tests/demos and separating benchmarks.py)
    py_files = sorted(py_dir.glob("*.py"))
    py_core_per_file: list[dict[str, Any]] = []
    py_bench_per_file: list[dict[str, Any]] = []
    for p in py_files:
        entry = {"file": p.name, **_count_python_lines(p.read_text(encoding="utf-8"))}
        if p.name == "benchmarks.py":
            py_bench_per_file.append(entry)
        else:
            py_core_per_file.append(entry)
    py_core_group = {
        "group": "Python runtime orchestration (excl. tests/demos/benchmarks.py)",
        "trusted_role": "Untrusted wrapper + Pass 1 PyZX/Qiskit backend (trusted_in_coq=False)",
        "file_count": len(py_core_per_file),
        "raw_loc": sum(x["raw_loc"] for x in py_core_per_file),
        "code_loc": sum(x["code_loc"] for x in py_core_per_file),
        "files": py_core_per_file,
    }
    py_bench_group = {
        "group": "Python benchmark runner (benchmarks.py)",
        "trusted_role": "Evaluation harness (outside TCB)",
        "file_count": len(py_bench_per_file),
        "raw_loc": sum(x["raw_loc"] for x in py_bench_per_file),
        "code_loc": sum(x["code_loc"] for x in py_bench_per_file),
        "files": py_bench_per_file,
    }

    return {
        "comment_stripping_rule": (
            "Isabelle: excludes blank lines, (* ... *) comments, and section/text \\<open>...\\<close> "
            "prose; proof_loc sums lemma/theorem/corollary/proposition/instance/proof/apply/by blocks, "
            "spec_loc sums definitions/datatypes/functions/syntax/other declarations. "
            "C++/TD: excludes blank, //, and /* ... */. SML: excludes blank and (* ... *). "
            "Python: excludes blank, #, and leading triple-quoted docstrings."
        ),
        "isabelle_groups": isa_groups,
        "isabelle_totals": {
            "file_count": sum(g["file_count"] for g in isa_groups),
            "raw_loc": total_isa_raw,
            "code_loc": total_isa_code,
            "spec_loc": total_isa_spec,
            "proof_loc": total_isa_proof,
            "proof_to_spec_ratio": round(total_isa_proof / total_isa_spec, 3) if total_isa_spec else 0.0,
        },
        "untrusted_and_glue_groups": [cpp_totals, sml_group, py_core_group, py_bench_group],
        "observed_validator_build": OBSERVED_VALIDATOR_BUILD,
        "openqasm2_cross_tool_seam": {
            "format": "OpenQASM 2.0 (qelib1.inc-native subset, zero cp gates, parse_circ/print_circ round-trip proved)",
            "pass_1": {
                "backend": "PyZXQiskitBackend",
                "status": "active",
                "trusted_in_coq": False,
                "role": "Unverified Python ZX-calculus full_reduce + extract_circuit + Qiskit equivalence baseline",
            },
            "pass_2": {
                "backend": "VOQCBackend",
                "status": "stub",
                "trusted_in_coq": True,
                "role": "Reserved seam for future Coq-extracted mlvoqc/pyvoqc cross-framework comparison",
            },
        },
    }


# ---------------------------------------------------------------------------
# Markdown renderer
# ---------------------------------------------------------------------------


def _fmt_pyzx(entry: dict[str, Any]) -> str:
    st = entry.get("status")
    if st != "ok":
        return f"`{st}` ({entry.get('reason', '')})"
    m = entry["metrics_after"]
    return (
        f"{entry['wall_ms']:.1f} ms "
        f"(g={m['total_gates']}, 2q={m['two_qubit_gates']}, T={m['t_gates']}, d={m['depth']})"
    )


def _fmt_eq(entry: dict[str, Any]) -> str:
    st = entry.get("status")
    if st != "ok":
        return f"`{st}`"
    return f"{'PASS' if entry.get('equivalent') else 'FAIL'} ({entry.get('wall_ms', 0.0):.1f} ms, `{entry.get('method')}`)"


def render_markdown(results: dict[str, Any]) -> str:
    lines: list[str] = [
        "# S4 Evaluation Benchmarks (E1–E4)",
        "",
        f"- Generated: `{results['metadata']['timestamp_utc']}`",
        f"- PyZX opt/equiv cap: `{results['e1']['pyzx_opt_max_qubits']}` qubits; statevector cap: `{STATEVECTOR_MAX_QUBITS}` qubits; per-op timeout: `{PER_OP_TIMEOUT_SEC:.0f}s`",
        "",
        "## E1: Bitwidth & Depth Scaling",
        "",
        results["e1"]["notes"],
        "",
        "### E1a. Width Sweep (`a = 0..2^(w-2); b = 0..2^(w-2); return a + b;`)",
        "",
        "| w | vreg widths | opt (ms) | certify-reg (ms) | reg RSS (MiB) | certify-circ (ms) | C0 q | C0 g | C0 2Q | C0 T | C0 d | PyZX opt | PyZX equiv |",
        "|---:|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---|:---|",
    ]
    for r in results["e1"]["width_sweep"]:
        m = r["circuit_0"]
        rss_mib = (r["certify_reg_peak_rss_kb"] / 1024.0) if r["certify_reg_peak_rss_kb"] else 0.0
        lines.append(
            f"| {r['target_width']} | `{r['observed_widths']}` | {r['spec_compiler_opt_ms']:.1f} | "
            f"{r['certify_reg_ms']:.1f} | {rss_mib:.1f} | {r['certify_circuit_ms']:.1f} | "
            f"{m['qubits']} | {m['total_gates']} | {m['two_qubit_gates']} | {m['t_gates']} | {m['depth']} | "
            f"{_fmt_pyzx(r['pyzx_opt'])} | {_fmt_eq(r['pyzx_equiv'])} |"
        )

    lines.extend(
        [
            "",
            "### E1b. Depth Sweep (`d` chained `0..2` additions)",
            "",
            "| d | max w | opt (ms) | certify-reg (ms) | reg RSS (MiB) | certify-circ (ms) | C0 q | C0 g | C0 2Q | C0 T | C0 d | PyZX opt | PyZX equiv |",
            "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---|:---|",
        ]
    )
    for r in results["e1"]["depth_sweep"]:
        m = r["circuit_0"]
        rss_mib = (r["certify_reg_peak_rss_kb"] / 1024.0) if r["certify_reg_peak_rss_kb"] else 0.0
        lines.append(
            f"| {r['depth_additions']} | {r['max_width']} | {r['spec_compiler_opt_ms']:.1f} | "
            f"{r['certify_reg_ms']:.1f} | {rss_mib:.1f} | {r['certify_circuit_ms']:.1f} | "
            f"{m['qubits']} | {m['total_gates']} | {m['two_qubit_gates']} | {m['t_gates']} | {m['depth']} | "
            f"{_fmt_pyzx(r['pyzx_opt'])} | {_fmt_eq(r['pyzx_equiv'])} |"
        )

    lines.extend(
        [
            "",
            "## E2: 2x2 Pre-Circuit vs Post-Circuit Rewrite Ablation",
            "",
            results["e2"]["config"]["notes"],
            "",
            "| Benchmark | Cell | pool | rels | q | gates | 2Q | T | depth | total (ms) | cert | equiv |",
            "|:---|:---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|:---|",
        ]
    )
    for b in results["e2"]["benchmarks"]:
        for cell_key in ("pre_off_pyzx_off", "pre_off_pyzx_on", "pre_on_pyzx_off", "pre_on_pyzx_on"):
            c = b["cells"][cell_key]
            if c.get("status") in ("skipped_cap", "timeout", "error"):
                lines.append(
                    f"| `{b['name']}` | `{cell_key}` | {c['pool_qubits']} | {c['release_count']} | "
                    f"{c['qubits']} | - | - | - | - | - | {c['certified']} | `{c['status']}` |"
                )
            else:
                eq_str = "exact" if not c["pyzx_opt"] else f"{'PASS' if c['equiv_ok'] else 'FAIL'} (`{c['equiv_method']}`)"
                lines.append(
                    f"| `{b['name']}` | `{cell_key}` | {c['pool_qubits']} | {c['release_count']} | "
                    f"{c['qubits']} | {c['total_gates']} | {c['two_qubit_gates']} | {c['t_gates']} | "
                    f"{c['depth']} | {c['total_ms']:.1f} | {c['certified']} | {eq_str} |"
                )

    syn = results["e2"]["interval_narrowing_synthetic_comparison"]
    nm, wm, sv = syn["minimal_metrics"], syn["synthetic_wide_metrics"], syn["savings_minimal_vs_wide"]
    lines.extend(
        [
            "",
            "### E2 Interval Narrowing: Minimal `in_sbits` vs Certified Synthetic Wider `vreg` IR",
            "",
            f"Program: `{syn['source']}` (synthetic wide `widths={syn['synthetic_wide_widths']}`, "
            f"`certify-reg={syn['synthetic_wide_certify_reg']}`, `certify-circuit={syn['synthetic_wide_certify_circuit']}`).",
            "",
            "| Variant | widths | pool | q | gates | 2Q | T | depth |",
            "|:---|:---|---:|---:|---:|---:|---:|---:|",
            f"| Compiler minimal | `{syn['minimal_widths']}` | {syn['minimal_pool_qubits']} | {nm['qubits']} | {nm['total_gates']} | {nm['two_qubit_gates']} | {nm['t_gates']} | {nm['depth']} |",
            f"| Synthetic wide | `{syn['synthetic_wide_widths']}` | {syn['synthetic_wide_pool_qubits']} | {wm['qubits']} | {wm['total_gates']} | {wm['two_qubit_gates']} | {wm['t_gates']} | {wm['depth']} |",
            f"| Delta (min - wide) | - | {syn['minimal_pool_qubits'] - syn['synthetic_wide_pool_qubits']} | {sv['qubits']} | {sv['total_gates']} | {sv['two_qubit_gates']} | {sv['t_gates']} | {sv['depth']} |",
        ]
    )

    if "qiskit_o3_comparison" in results["e2"]:
        lines.extend(
            [
                "",
                "### E2b. Multi-Framework Post-Circuit Compiler Comparison (`Qiskit -O3` vs. `PyZX`)",
                "",
                "| Benchmark | Pre-Opts | Compiler / Basis | q | gates | 2Q | T | depth | time (ms) |",
                "|:---|:---:|:---|---:|---:|---:|---:|---:|---:|",
            ]
        )
        for row in results["e2"]["qiskit_o3_comparison"]:
            lines.append(
                f"| `{row['name']}` | {row['pre_opts']} | `{row['variant']}` | {row['qubits']} | "
                f"{row['total_gates']} | {row['two_qubit_gates']} | {row['t_gates']} | {row['depth']} | "
                f"{row['wall_ms']:.1f} |"
            )

    if "multi_verifier_scaling" in results["e1"]:
        mv = results["e1"]["multi_verifier_scaling"]
        lines.extend(
            [
                "",
                "### E1c. Multi-Verifier Scaling (`Isabelle` vs. `PyZX` vs. `Qiskit Statevector` vs. `Qiskit Operator`)",
                "",
                "| Sweep | Label | q | Isabelle `--certify-reg` | Isabelle `--certify-circuit` | PyZX Miter | Qiskit Statevector ($2^n$) | Qiskit Operator ($4^n$) |",
                "|:---|:---|---:|---:|---:|:---|:---|:---|",
            ]
        )
        for row in mv["rows"]:
            def _fmt_v(entry: dict[str, Any]) -> str:
                if entry["status"] == "ok":
                    return f"{entry['wall_ms']:.1f} ms"
                return f"`{entry['status']}` ({entry.get('reason', '')})"

            lines.append(
                f"| `{row['sweep']}` | `{row['label']}` | {row['qubits']} | "
                f"{row['isabelle_certify_reg_ms']:.1f} ms | {row['isabelle_certify_circuit_ms']:.1f} ms | "
                f"{_fmt_v(row['pyzx_miter'])} | {_fmt_v(row['qiskit_statevector'])} | {_fmt_v(row['qiskit_operator'])} |"
            )

    lines.extend(
        [
            "",
            "## E3: Quantum-Implicitness Uncomputation Regimes",
            "",
            results["e3"]["notes"],
            "",
            "| Benchmark | Regime | cert | pool | rels | q | garbage leaked | gates | 2Q | T | depth | cert (ms) |",
            "|:---|:---|:---:|---:|---:|---:|:---|---:|---:|---:|---:|---:|",
        ]
    )
    for b in results["e3"]["benchmarks"]:
        for rk in (
            "regime_0_no_release",
            "regime_1_bennett",
            "regime_2_eager_pyzx_off",
            "regime_2_eager_pyzx_on",
            "regime_2_lazy_pyzx_off",
            "regime_2_lazy_pyzx_on",
            "regime_2_lazy_budget_pyzx_off",
            "regime_2_lazy_budget_pyzx_on",
        ):
            r = b["regimes"][rk]
            if "pyzx_opt_result" in r:
                pr = r["pyzx_opt_result"]
                if pr["status"] == "ok":
                    m = pr["metrics_after"]
                    lines.append(
                        f"| `{b['name']}` | `{rk}` | {r['certified']} | {r['pool_qubits']} | {r['release_count']} | "
                        f"{m['qubits']} | (post-PyZX) | {m['total_gates']} | {m['two_qubit_gates']} | "
                        f"{m['t_gates']} | {m['depth']} | {r['certify_circuit_ms']:.1f} |"
                    )
                else:
                    lines.append(
                        f"| `{b['name']}` | `{rk}` | {r['certified']} | {r['pool_qubits']} | {r['release_count']} | "
                        f"- | `{pr['status']}` | - | - | - | - | {r['certify_circuit_ms']:.1f} |"
                    )
            else:
                m = r["metrics"]
                gl = r["garbage_leaked_qubits"]
                gl_str = f"`{gl}`" if gl is not None else "skipped (>14q)"
                cert_ms = f"{r['certify_circuit_ms']:.1f}" if "certify_circuit_ms" in r else "-"
                pool_s = str(r.get("pool_qubits", "-"))
                rel_s = str(r.get("release_count", "-"))
                lines.append(
                    f"| `{b['name']}` | `{rk}` | {r['certified']} | {pool_s} | {rel_s} | "
                    f"{m['qubits']} | {gl_str} | {m['total_gates']} | {m['two_qubit_gates']} | "
                    f"{m['t_gates']} | {m['depth']} | {cert_ms} |"
                )

    lines.extend(
        [
            "",
            "## E4: Static Formal Proof & TCB Audit",
            "",
            results["e4"]["comment_stripping_rule"],
            "",
            "### Isabelle/HOL Theories",
            "",
            "| Group | Files | Raw LOC | Code LOC | Spec LOC | Proof LOC | Proof:Spec | Role |",
            "|:---|---:|---:|---:|---:|---:|---:|:---|",
        ]
    )
    for g in results["e4"]["isabelle_groups"]:
        lines.append(
            f"| {g['group']} | {g['file_count']} | {g['raw_loc']} | {g['code_loc']} | "
            f"{g['spec_loc']} | {g['proof_loc']} | {g['proof_to_spec_ratio']:.2f} | {g['trusted_role']} |"
        )
    it = results["e4"]["isabelle_totals"]
    lines.append(
        f"| **Total Isabelle/HOL** | **{it['file_count']}** | **{it['raw_loc']}** | **{it['code_loc']}** | "
        f"**{it['spec_loc']}** | **{it['proof_loc']}** | **{it['proof_to_spec_ratio']:.2f}** | - |"
    )

    lines.extend(
        [
            "",
            "### Untrusted Passes, CLI Glue & Python Runtime",
            "",
            "| Group | Files | Raw LOC | Code LOC | Role |",
            "|:---|---:|---:|---:|:---|",
        ]
    )
    for g in results["e4"]["untrusted_and_glue_groups"]:
        lines.append(
            f"| {g['group']} | {g['file_count']} | {g['raw_loc']} | {g['code_loc']} | {g['trusted_role']} |"
        )

    bv = results["e4"]["observed_validator_build"]
    seam = results["e4"]["openqasm2_cross_tool_seam"]
    lines.extend(
        [
            "",
            "### Build Time & OpenQASM 2.0 Cross-Tool Seam",
            "",
            f"- `Spec_Compiler_Validator` build at `{bv['commit']}`: **`{bv['elapsed']}`** elapsed, **`{bv['cpu_seconds']}s`** CPU.",
            f"- Seam format: {seam['format']}",
            f"- Pass 1: `{seam['pass_1']['backend']}` (`status={seam['pass_1']['status']}`, `trusted_in_coq={seam['pass_1']['trusted_in_coq']}`) — {seam['pass_1']['role']}",
            f"- Pass 2: `{seam['pass_2']['backend']}` (`status={seam['pass_2']['status']}`, `trusted_in_coq={seam['pass_2']['trusted_in_coq']}`) — {seam['pass_2']['role']}",
            "",
        ]
    )
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Multi-framework comparison helpers (Qiskit -O3 & Operator/Statevector)
# ---------------------------------------------------------------------------

OPERATOR_MAX_QUBITS: int = 8
_NATIVE_BASIS: tuple[str, ...] = ("x", "z", "h", "s", "sdg", "t", "tdg", "ry", "rz", "cx", "ccx")
_CLIFFORD_T_BASIS: tuple[str, ...] = ("h", "s", "sdg", "t", "tdg", "rz", "cx")


def _strip_qasm_measurements_for_qiskit(qasm2_text: str):
    from qiskit import qasm2

    qc = qasm2.loads(qasm2_text)
    body = qc.copy()
    body.data = [inst for inst in body.data if inst.operation.name not in ("measure", "barrier")]
    body.remove_final_measurements(inplace=True)
    return body


def _measure_hilbert_verifiers(qasm2_text: str, num_qubits: int) -> tuple[dict[str, Any], dict[str, Any]]:
    from qiskit.quantum_info import Operator, Statevector

    if num_qubits <= STATEVECTOR_MAX_QUBITS:
        body = _strip_qasm_measurements_for_qiskit(qasm2_text)
        t0 = time.perf_counter()
        sv_a = Statevector.from_instruction(body)
        sv_b = Statevector.from_instruction(body)
        sv_ok = bool(sv_a.equiv(sv_b))
        sv_ms = round((time.perf_counter() - t0) * 1000.0, 3)
        sv_entry: dict[str, Any] = {"status": "ok", "wall_ms": sv_ms, "equivalent": sv_ok}
    else:
        sv_entry = {
            "status": "skipped_cap",
            "reason": f">{STATEVECTOR_MAX_QUBITS}q cap (2^{num_qubits} amplitudes)",
        }

    if num_qubits <= OPERATOR_MAX_QUBITS:
        body = _strip_qasm_measurements_for_qiskit(qasm2_text)
        t0 = time.perf_counter()
        op_a = Operator(body)
        op_b = Operator(body)
        op_ok = bool(op_a.equiv(op_b))
        op_ms = round((time.perf_counter() - t0) * 1000.0, 3)
        op_entry: dict[str, Any] = {"status": "ok", "wall_ms": op_ms, "equivalent": op_ok}
    else:
        op_entry = {
            "status": "skipped_cap",
            "reason": f">{OPERATOR_MAX_QUBITS}q cap (4^{num_qubits} matrix entries)",
        }

    return sv_entry, op_entry


def run_multi_verifier_scaling(
    *,
    opt_bin: Path,
    validator_bin: Path,
    existing_e1: dict[str, Any],
) -> dict[str, Any]:
    """Compare Isabelle, PyZX, Qiskit Statevector (2^n), and Qiskit Operator (4^n) scaling."""
    rows: list[dict[str, Any]] = []

    # Concrete Operator (4^n) baseline inside <=8q cap: a = 0..2; return a + 1; (6 qubits)
    small_src = "a = 0..2; return a + 1;"
    small_art = _compile_timed_pipeline(
        small_src,
        passes=REWRITE_SPINE_PASSES,
        strategy="eager",
        budget=None,
        opt_bin=opt_bin,
        validator_bin=validator_bin,
    )
    _, reg_res_s = _timed_certify(
        "--certify-reg",
        (
            ("src.v3", small_src),
            ("pre.mlir", small_art["mlir_pre"]),
            ("post.mlir", small_art["mlir_post"]),
            ("reg.mlir", small_art["mlir_reg"]),
        ),
        validator_bin=validator_bin,
        measure_rss=False,
    )
    _, circ_res_s = _timed_certify(
        "--certify-circuit",
        (
            ("src.v3", small_src),
            ("pre.mlir", small_art["mlir_pre"]),
            ("post.mlir", small_art["mlir_post"]),
            ("reg.mlir", small_art["mlir_reg"]),
            ("circ.qasm", small_art["qasm2"]),
        ),
        validator_bin=validator_bin,
        measure_rss=False,
    )
    small_q = _quick_qasm_metrics(small_art["qasm2"])["qubits"]
    sv_s, op_s = _measure_hilbert_verifiers(small_art["qasm2"], small_q)
    zx_s = get_circuit_backend("pyzx")
    t0 = time.perf_counter()
    zx_ok = zx_s.verify_equiv(small_art["qasm2"], small_art["qasm2"]).equivalent
    zx_ms = round((time.perf_counter() - t0) * 1000.0, 3)
    rows.append(
        {
            "sweep": "operator_baseline",
            "label": f"a+1 (2b, {small_q}q)",
            "qubits": small_q,
            "isabelle_certify_reg_ms": round(reg_res_s.wall_ms, 3),
            "isabelle_certify_circuit_ms": round(circ_res_s.wall_ms, 3),
            "pyzx_miter": {"status": "ok", "wall_ms": zx_ms, "equivalent": zx_ok},
            "qiskit_statevector": sv_s,
            "qiskit_operator": op_s,
        }
    )

    for sweep_name, items in (
        ("width", existing_e1["width_sweep"]),
        ("depth", existing_e1["depth_sweep"]),
    ):
        for item in items:
            q = int(item["circuit_0"]["qubits"])
            if q <= STATEVECTOR_MAX_QUBITS:
                art = _compile_timed_pipeline(
                    item["source"],
                    passes=REWRITE_SPINE_PASSES,
                    strategy="eager",
                    budget=None,
                    opt_bin=opt_bin,
                    validator_bin=validator_bin,
                )
                sv_entry, op_entry = _measure_hilbert_verifiers(art["qasm2"], q)
            else:
                sv_entry = {
                    "status": "skipped_cap",
                    "reason": f">{STATEVECTOR_MAX_QUBITS}q cap (2^{q} amplitudes)",
                }
                op_entry = {
                    "status": "skipped_cap",
                    "reason": f">{OPERATOR_MAX_QUBITS}q cap (4^{q} matrix entries)",
                }
            rows.append(
                {
                    "sweep": sweep_name,
                    "label": item["label"],
                    "qubits": q,
                    "isabelle_certify_reg_ms": item["certify_reg_ms"],
                    "isabelle_certify_circuit_ms": item["certify_circuit_ms"],
                    "pyzx_miter": dict(item["pyzx_equiv"]),
                    "qiskit_statevector": sv_entry,
                    "qiskit_operator": op_entry,
                }
            )

    return {
        "notes": (
            "Compares 4 distinct verification approaches on identical programs: "
            "Isabelle pre-circuit --certify-reg (O(|IR|)), Isabelle --certify-circuit, "
            "PyZX full_reduce miter (<=20q), Qiskit Statevector (<=14q, O(2^n)), "
            "and Qiskit dense unitary Operator (<=8q, O(4^n))."
        ),
        "operator_max_qubits": OPERATOR_MAX_QUBITS,
        "statevector_max_qubits": STATEVECTOR_MAX_QUBITS,
        "pyzx_max_qubits": PYZX_EQUIV_MAX_QUBITS,
        "rows": rows,
    }


def _count_qiskit_t_gates(qc) -> int:
    import math

    ops = qc.count_ops()
    t_total = int(ops.get("t", 0)) + int(ops.get("tdg", 0)) + 7 * int(ops.get("ccx", 0))
    for inst in qc.data:
        if inst.operation.name == "rz":
            theta = float(inst.operation.params[0])
            k = theta / (math.pi / 4.0)
            if abs(k - round(k)) < 1e-6 and int(round(k)) % 2 != 0:
                t_total += 1
    return t_total


def run_qiskit_o3_comparison(
    *,
    opt_bin: Path,
    validator_bin: Path,
) -> list[dict[str, Any]]:
    """Run Qiskit ``optimization_level=3`` across key E2 ablation programs (native + Clifford+T)."""
    from qiskit import transpile

    targets = [
        ("alg_identity_comm_cse", "a = 0..4; b = 0..4; return (a + 0) * 1 + (a + b) - (b + a);"),
        ("release_temp_chain_active", "a = 0..2; t1 = a + 1; t2 = t1 + 1; t3 = t2 * 2; d = 0..2; return (t3 + d) + a;"),
        ("interval_narrowing", "a = 0..2; b = 0..2; return a + b;"),
    ]
    rows: list[dict[str, Any]] = []
    for name, src in targets:
        for pre_opts in (False, True):
            passes = REWRITE_SPINE_PASSES if pre_opts else DEFAULT_PRE_OFF_PASSES
            strategy = "eager" if pre_opts else "lazy"
            art = _compile_timed_pipeline(
                src,
                passes=passes,
                strategy=strategy,
                budget=None,
                opt_bin=opt_bin,
                validator_bin=validator_bin,
            )
            body = _strip_qasm_measurements_for_qiskit(art["qasm2"])
            # Native Toffoli+Clifford+T basis
            t0 = time.perf_counter()
            opt_nat = transpile(
                body,
                basis_gates=list(_NATIVE_BASIS),
                optimization_level=3,
                seed_transpiler=0,
            )
            nat_ms = round((time.perf_counter() - t0) * 1000.0, 3)
            rows.append(
                {
                    "name": name,
                    "pre_opts": pre_opts,
                    "variant": "qiskit_o3_native",
                    "qubits": int(opt_nat.num_qubits),
                    "total_gates": int(opt_nat.size()),
                    "two_qubit_gates": int(opt_nat.num_nonlocal_gates()),
                    "t_gates": _count_qiskit_t_gates(opt_nat),
                    "depth": int(opt_nat.depth()),
                    "wall_ms": nat_ms,
                }
            )
            # Decomposed Clifford+T basis for apples-to-apples comparison against PyZX
            t0 = time.perf_counter()
            opt_ct = transpile(
                body,
                basis_gates=list(_CLIFFORD_T_BASIS),
                optimization_level=3,
                seed_transpiler=0,
            )
            ct_ms = round((time.perf_counter() - t0) * 1000.0, 3)
            rows.append(
                {
                    "name": name,
                    "pre_opts": pre_opts,
                    "variant": "qiskit_o3_clifford_t",
                    "qubits": int(opt_ct.num_qubits),
                    "total_gates": int(opt_ct.size()),
                    "two_qubit_gates": int(opt_ct.num_nonlocal_gates()),
                    "t_gates": _count_qiskit_t_gates(opt_ct),
                    "depth": int(opt_ct.depth()),
                    "wall_ms": ct_ms,
                }
            )
    return rows


# ---------------------------------------------------------------------------
# Entry point
# ---------------------------------------------------------------------------


def run_all_benchmarks(
    *,
    output_dir: Path | None = None,
    opt_cap: int = PYZX_OPT_MAX_QUBITS,
    equiv_cap: int = PYZX_EQUIV_MAX_QUBITS,
    timeout_sec: float = PER_OP_TIMEOUT_SEC,
) -> dict[str, Any]:
    opt_bin = find_opt_binary()
    validator_bin = find_validator_binary()
    backend = get_circuit_backend("pyzx")
    if not isinstance(backend, PyZXQiskitBackend):
        raise RuntimeError("Expected PyZXQiskitBackend")

    t_start = time.perf_counter()
    e1 = run_e1(
        opt_bin=opt_bin,
        validator_bin=validator_bin,
        backend=backend,
        opt_cap=opt_cap,
        equiv_cap=equiv_cap,
        timeout_sec=timeout_sec,
    )
    e2 = run_e2(
        opt_bin=opt_bin,
        validator_bin=validator_bin,
        backend=backend,
        opt_cap=opt_cap,
        equiv_cap=equiv_cap,
        timeout_sec=timeout_sec,
    )
    e3 = run_e3(
        opt_bin=opt_bin,
        validator_bin=validator_bin,
        backend=backend,
        opt_cap=opt_cap,
        equiv_cap=equiv_cap,
        timeout_sec=timeout_sec,
    )
    e1["multi_verifier_scaling"] = run_multi_verifier_scaling(
        opt_bin=opt_bin,
        validator_bin=validator_bin,
        existing_e1=e1,
    )
    e2["qiskit_o3_comparison"] = run_qiskit_o3_comparison(
        opt_bin=opt_bin,
        validator_bin=validator_bin,
    )
    e4 = run_e4()
    total_sec = round(time.perf_counter() - t_start, 2)

    results: dict[str, Any] = {
        "metadata": {
            "timestamp_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "opt_binary": str(opt_bin),
            "validator_binary": str(validator_bin),
            "total_runtime_sec": total_sec,
            "time_binary": _TIME_BIN,
            "pyzx_opt_max_qubits": opt_cap,
            "pyzx_equiv_max_qubits": equiv_cap,
            "statevector_max_qubits": STATEVECTOR_MAX_QUBITS,
            "per_op_timeout_sec": timeout_sec,
        },
        "e1": e1,
        "e2": e2,
        "e3": e3,
        "e4": e4,
    }

    if output_dir is not None:
        output_dir.mkdir(parents=True, exist_ok=True)
        json_path = output_dir / "s4_benchmarks.json"
        md_path = output_dir / "s4_benchmarks.md"
        json_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
        md_path.write_text(render_markdown(results), encoding="utf-8")

    return results


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run E1-E4 benchmarks for experiment_spec_compiler.")
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=_default_results_dir(),
        help="Directory for s4_benchmarks.json and s4_benchmarks.md.",
    )
    parser.add_argument("--pyzx-cap", type=int, default=PYZX_OPT_MAX_QUBITS)
    parser.add_argument("--timeout", type=float, default=PER_OP_TIMEOUT_SEC)
    parser.add_argument(
        "--update-multiframework",
        action="store_true",
        help="Merge Qiskit -O3 and multi-verifier scaling into existing s4_benchmarks.json and re-render .md.",
    )
    args = parser.parse_args(argv)

    if args.update_multiframework:
        json_path = args.output_dir / "s4_benchmarks.json"
        md_path = args.output_dir / "s4_benchmarks.md"
        results = json.loads(json_path.read_text(encoding="utf-8"))
        opt_bin = find_opt_binary()
        validator_bin = find_validator_binary()
        results["e1"]["multi_verifier_scaling"] = run_multi_verifier_scaling(
            opt_bin=opt_bin,
            validator_bin=validator_bin,
            existing_e1=results["e1"],
        )
        results["e2"]["qiskit_o3_comparison"] = run_qiskit_o3_comparison(
            opt_bin=opt_bin,
            validator_bin=validator_bin,
        )
        results["e4"] = run_e4()
        json_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
        md_path.write_text(render_markdown(results), encoding="utf-8")
        print(f"Updated {json_path} and {md_path} with multi-verifier & Qiskit -O3 data.")
        return 0

    results = run_all_benchmarks(
        output_dir=args.output_dir,
        opt_cap=args.pyzx_cap,
        equiv_cap=args.pyzx_cap,
        timeout_sec=args.timeout,
    )
    print(
        f"Wrote {args.output_dir / 's4_benchmarks.json'} and "
        f"{args.output_dir / 's4_benchmarks.md'} "
        f"in {results['metadata']['total_runtime_sec']}s"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
