"""Pluggable OpenQASM 2.0 circuit optimization, metrics, and equivalence backends.

Pass 1 (``PyZXQiskitBackend``) uses PyZX and Qiskit 2.x directly in Python and
is explicitly **outside** the Isabelle/HOL and Coq Trusted Computing Bases
(``trusted_in_coq = False``). It serves as the reproducible Python baseline over
the exact OpenQASM 2.0 ``Circuit_0`` seam emitted by ``spec-validator``.

Pass 2 (``VOQCBackend``) is a stub reserved for future integration with the
Coq-verified VOQC optimizer (``mlvoqc`` / ``pyvoqc``) over the identical
OpenQASM 2.0 interface (``trusted_in_coq = True``).
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
import importlib.util
import math
from typing import Any

CLIFFORD_T_BASIS: tuple[str, ...] = (
    "cx",
    "h",
    "s",
    "sdg",
    "t",
    "tdg",
    "x",
    "z",
    "rz",
)
MAX_STATEVECTOR_QUBITS: int = 14
MAX_OPERATOR_QUBITS: int = 8
DEFAULT_TOL: float = 1e-9
_PI_OVER_4: float = math.pi / 4.0


class CircuitValidationError(ValueError):
    """Raised when OpenQASM 2.0 text fails parsing or violates subset constraints."""


@dataclass(frozen=True)
class CircuitMetrics:
    """Gate and wire counts for an OpenQASM 2.0 circuit computed via Qiskit."""

    qubits: int
    total_gates: int
    two_qubit_gates: int
    t_gates: int
    depth: int
    measurements: int
    ops: dict[str, int]


@dataclass(frozen=True)
class CircuitOptResult:
    """Result of optimizing an OpenQASM 2.0 circuit through a ``CircuitBackend``."""

    backend: str
    trusted_in_coq: bool
    qasm2: str
    metrics_before: CircuitMetrics
    metrics_after: CircuitMetrics
    notes: str = ""


@dataclass(frozen=True)
class CircuitEquivResult:
    """Result of checking equivalence between two OpenQASM 2.0 circuits."""

    equivalent: bool
    backend: str
    trusted_in_coq: bool
    method: str
    zx_equivalent: bool | None = None
    statevector_equivalent: bool | None = None
    leaked_qubits_a: tuple[int, ...] = ()
    leaked_qubits_b: tuple[int, ...] = ()
    details: str = ""


class SimulatedDistribution(dict[int, float]):
    """Born-rule output distribution mapping signed two's-complement ints to probabilities.

    Behaves as a standard ``dict[int, float]`` while also carrying metadata about
    measured qubits and any non-measured ancilla qubits left non-zero.
    """

    def __init__(
        self,
        data: Mapping[int, float],
        *,
        leaked_qubits: tuple[int, ...] = (),
        measured_qubits: tuple[int, ...] = (),
        num_qubits: int = 0,
    ) -> None:
        super().__init__(data)
        self.leaked_qubits: tuple[int, ...] = leaked_qubits
        self.measured_qubits: tuple[int, ...] = measured_qubits
        self.num_qubits: int = num_qubits


@dataclass(frozen=True)
class DistributionCheckResult:
    """Comparison of a simulated OpenQASM 2.0 distribution against an expected map."""

    matches: bool
    actual: SimulatedDistribution
    expected: dict[int, float]
    leaked_qubits: tuple[int, ...]
    max_error: float
    details: str = ""


class CircuitBackend(ABC):
    """Abstract pluggable backend operating over OpenQASM 2.0 circuit text."""

    name: str
    trusted_in_coq: bool

    @abstractmethod
    def available(self) -> bool:
        """Return ``True`` when the backend's runtime dependencies are installed."""

    @abstractmethod
    def metrics(self, qasm2_text: str) -> CircuitMetrics:
        """Compute structural and gate-count metrics for ``qasm2_text``."""

    @abstractmethod
    def optimize(self, qasm2_text: str) -> CircuitOptResult:
        """Optimize ``qasm2_text`` and return updated OpenQASM 2.0 text and metrics."""

    @abstractmethod
    def verify_equiv(self, qasm2_a: str, qasm2_b: str) -> CircuitEquivResult:
        """Verify equivalence between two OpenQASM 2.0 circuits."""


def _import_qiskit() -> tuple[Any, Any, Any, Any]:
    from qiskit import QuantumCircuit, qasm2, transpile
    from qiskit.quantum_info import Operator, Statevector

    return QuantumCircuit, qasm2, transpile, (Operator, Statevector)


def _import_pyzx() -> Any:
    import pyzx

    return pyzx


def _signed_from_bits(raw: int, width: int) -> int:
    if width <= 0:
        return 0
    sign_bit = 1 << (width - 1)
    return raw - (1 << width) if (raw & sign_bit) else raw


def _load_qiskit_circuit(qasm2_text: str, *, forbid_cp: bool = True) -> Any:
    if not isinstance(qasm2_text, str) or not qasm2_text.strip():
        raise CircuitValidationError("OpenQASM 2.0 input is empty")
    _, qasm2, _, _ = _import_qiskit()
    try:
        circuit = qasm2.loads(qasm2_text)
    except Exception as exc:
        raise CircuitValidationError(f"Invalid OpenQASM 2.0: {exc}") from exc
    if forbid_cp and "cp" in circuit.count_ops():
        raise CircuitValidationError(
            "Controlled-phase gate 'cp' is disallowed in the CircuitSyntax OpenQASM 2.0 subset"
        )
    return circuit


def _measured_qubits(circuit: Any) -> list[int]:
    """Return qubits measured into the ``result`` register (or all clbits), LSB first."""
    result_pairs: list[tuple[int, int]] = []
    all_pairs: list[tuple[int, int]] = []
    for instruction in circuit.data:
        if instruction.operation.name != "measure":
            continue
        clbit = instruction.clbits[0]
        qubit_idx = circuit.find_bit(instruction.qubits[0]).index
        bit_loc = circuit.find_bit(clbit)
        all_pairs.append((bit_loc.index, qubit_idx))
        if any(reg.name == "result" for reg, _ in bit_loc.registers):
            reg_idx = next(idx for reg, idx in bit_loc.registers if reg.name == "result")
            result_pairs.append((reg_idx, qubit_idx))
    pairs = result_pairs if result_pairs else all_pairs
    return [qubit for _, qubit in sorted(pairs)]


def _strip_measurements(circuit: Any) -> tuple[Any, list[int]]:
    seen_measure = False
    for instruction in circuit.data:
        name = instruction.operation.name
        if name == "measure":
            seen_measure = True
        elif seen_measure and name != "barrier":
            raise CircuitValidationError(
                "Mid-circuit measurements are not supported by the unitary Circuit_0 seam"
            )
    measured = _measured_qubits(circuit)
    body = circuit.remove_final_measurements(inplace=False)
    return body, measured


def _attach_measurements_qasm2(qasm2_body: str, measured: list[int]) -> str:
    text = qasm2_body.rstrip()
    if not measured:
        return text + "\n"
    lines = [text, f"creg result[{len(measured)}];"]
    for bit_idx, qubit_idx in enumerate(measured):
        lines.append(f"measure q[{qubit_idx}] -> result[{bit_idx}];")
    return "\n".join(lines) + "\n"


def _is_odd_pi_over_4(angle: float, tol: float = 1e-8) -> bool:
    scaled = angle / _PI_OVER_4
    nearest = round(scaled)
    return abs(scaled - nearest) <= tol and (nearest % 2 != 0)


def _count_t_gates(circuit: Any, ops: dict[str, int]) -> int:
    """Count explicit T/Tdg gates, odd-(pi/4) Rz gates, plus 7 per Toffoli (``ccx``)."""
    count = ops.get("t", 0) + ops.get("tdg", 0) + 7 * ops.get("ccx", 0)
    for instruction in circuit.data:
        if instruction.operation.name == "rz" and instruction.operation.params:
            angle = float(instruction.operation.params[0])
            if _is_odd_pi_over_4(angle):
                count += 1
    return count


def _transpile_to_clifford_t(body: Any) -> str:
    _, qasm2, transpile, _ = _import_qiskit()
    expanded = transpile(body, basis_gates=list(CLIFFORD_T_BASIS), optimization_level=0)
    return qasm2.dumps(expanded)


def _pyzx_parse_body(body: Any) -> Any:
    zx = _import_pyzx()
    _, qasm2, _, _ = _import_qiskit()
    try:
        return zx.Circuit.from_qasm(qasm2.dumps(body))
    except Exception as exc:
        raise CircuitValidationError(f"PyZX failed to parse OpenQASM 2.0 body: {exc}") from exc


def validate_qasm2_parseable(qasm2_text: str, *, forbid_cp: bool = True) -> None:
    """Validate that ``qasm2_text`` parses cleanly in both Qiskit and PyZX."""
    circuit = _load_qiskit_circuit(qasm2_text, forbid_cp=forbid_cp)
    body, _ = _strip_measurements(circuit)
    if importlib.util.find_spec("pyzx") is not None:
        _pyzx_parse_body(body)


def simulate_qasm2_distribution(
    qasm2_text: str,
    *,
    tol: float = DEFAULT_TOL,
    max_qubits: int = MAX_STATEVECTOR_QUBITS,
) -> SimulatedDistribution:
    """Simulate ``qasm2_text`` from ``|0...0>`` using Qiskit ``Statevector``.

    Measures the ``result`` classical register (or all measured bits if no
    ``result`` register is named) into signed two's-complement integers. Any
    non-measured qubit with marginal ``|1>`` probability exceeding ``tol`` is
    recorded on ``result.leaked_qubits``.
    """
    circuit = _load_qiskit_circuit(qasm2_text, forbid_cp=True)
    body, measured = _strip_measurements(circuit)
    num_qubits = circuit.num_qubits
    if num_qubits > max_qubits:
        raise ValueError(
            f"Circuit has {num_qubits} qubits, exceeding statevector limit {max_qubits}"
        )
    if not measured:
        return SimulatedDistribution(
            {},
            leaked_qubits=(),
            measured_qubits=(),
            num_qubits=num_qubits,
        )

    _, _, _, (_, Statevector) = _import_qiskit()
    state = Statevector.from_instruction(body)
    probs = state.probabilities()

    measured_set = set(measured)
    width = len(measured)
    distribution: dict[int, float] = {}
    leaked_prob: dict[int, float] = {q: 0.0 for q in range(num_qubits) if q not in measured_set}

    for basis_idx, prob in enumerate(probs):
        p = float(prob)
        if p <= 0.0:
            continue
        raw = 0
        for bit_pos, qubit_idx in enumerate(measured):
            if (basis_idx >> qubit_idx) & 1:
                raw |= 1 << bit_pos
        val = _signed_from_bits(raw, width)
        distribution[val] = distribution.get(val, 0.0) + p
        for qubit_idx in leaked_prob:
            if (basis_idx >> qubit_idx) & 1:
                leaked_prob[qubit_idx] += p

    filtered = {k: v for k, v in sorted(distribution.items()) if v > tol}
    leaked = tuple(sorted(q for q, p in leaked_prob.items() if p > tol))
    return SimulatedDistribution(
        filtered,
        leaked_qubits=leaked,
        measured_qubits=tuple(measured),
        num_qubits=num_qubits,
    )


def expected_reg_distribution_check(
    qasm2_text: str,
    expected: Mapping[int, float],
    *,
    tol: float = 1e-6,
    require_clean_ancillas: bool = True,
    max_qubits: int = MAX_STATEVECTOR_QUBITS,
) -> DistributionCheckResult:
    """Compare the simulated output distribution of ``qasm2_text`` to ``expected``."""
    actual = simulate_qasm2_distribution(qasm2_text, max_qubits=max_qubits)
    exp_dict = {int(k): float(v) for k, v in sorted(expected.items())}
    all_keys = set(actual.keys()) | set(exp_dict.keys())
    max_err = max(
        (abs(actual.get(k, 0.0) - exp_dict.get(k, 0.0)) for k in all_keys),
        default=0.0,
    )
    dist_ok = max_err <= tol
    leak_ok = (not require_clean_ancillas) or (not actual.leaked_qubits)
    reasons: list[str] = []
    if not dist_ok:
        reasons.append(
            f"distribution mismatch (max_err={max_err:.3e} > tol={tol:.3e}): "
            f"actual={dict(actual)}, expected={exp_dict}"
        )
    if not leak_ok:
        reasons.append(f"non-zero leaked ancilla qubits: {list(actual.leaked_qubits)}")
    return DistributionCheckResult(
        matches=(dist_ok and leak_ok),
        actual=actual,
        expected=exp_dict,
        leaked_qubits=actual.leaked_qubits,
        max_error=max_err,
        details="; ".join(reasons) if reasons else "OK",
    )


def _zx_miter_is_identity(zx: Any, circ_a: Any, circ_b: Any) -> bool:
    """Return ``True`` when ``circ_a`` followed by ``circ_b^dagger`` simplifies to identity."""
    if circ_a.qubits != circ_b.qubits:
        return False
    try:
        if circ_a.verify_equality(circ_b, up_to_swaps=False, up_to_global_phase=True):
            return True
    except Exception:
        pass
    try:
        miter = circ_a.copy()
        miter.add_circuit(circ_b.adjoint())
        graph = miter.to_graph()
        zx.simplify.full_reduce(graph)
        inputs = graph.inputs()
        outputs = graph.outputs()
        if len(inputs) != len(outputs):
            return False
        if graph.num_vertices() != len(inputs) + len(outputs):
            return False
        if graph.num_edges() != len(inputs):
            return False
        return all(
            graph.connected(inp, out) and graph.edge_type(graph.edge(inp, out)) == 1
            for inp, out in zip(inputs, outputs)
        )
    except Exception:
        return False


class PyZXQiskitBackend(CircuitBackend):
    """Pass 1 unverified Python backend using PyZX ZX-calculus and Qiskit 2.x.

    .. warning::
        This backend is **not** verified in Coq or Isabelle/HOL
        (``trusted_in_coq = False``). It provides fast, reproducible circuit
        optimization and checking over the OpenQASM 2.0 ``Circuit_0`` seam for
        Pass 1 evaluation, and is designed to sit beside a future Coq-extracted
        ``VOQCBackend`` for cross-framework comparison.
    """

    name: str = "pyzx"
    trusted_in_coq: bool = False

    def available(self) -> bool:
        return (
            importlib.util.find_spec("pyzx") is not None
            and importlib.util.find_spec("qiskit") is not None
        )

    def metrics(self, qasm2_text: str) -> CircuitMetrics:
        circuit = _load_qiskit_circuit(qasm2_text, forbid_cp=True)
        _strip_measurements(circuit)
        ops = {str(k): int(v) for k, v in circuit.count_ops().items()}
        measurements = ops.get("measure", 0)
        return CircuitMetrics(
            qubits=int(circuit.num_qubits),
            total_gates=int(circuit.size() - measurements),
            two_qubit_gates=int(circuit.num_nonlocal_gates()),
            t_gates=_count_t_gates(circuit, ops),
            depth=int(circuit.depth()),
            measurements=measurements,
            ops=ops,
        )

    def optimize(self, qasm2_text: str) -> CircuitOptResult:
        zx = _import_pyzx()
        circuit = _load_qiskit_circuit(qasm2_text, forbid_cp=True)
        metrics_before = self.metrics(qasm2_text)
        body, measured = _strip_measurements(circuit)

        expanded_qasm = _transpile_to_clifford_t(body)
        graph = zx.Circuit.from_qasm(expanded_qasm).to_graph()
        zx.simplify.full_reduce(graph)
        extracted = zx.basic_optimization(zx.extract_circuit(graph.copy()).to_basic_gates())

        opt_body_qasm = extracted.to_qasm()
        opt_qasm = _attach_measurements_qasm2(opt_body_qasm, measured)
        validate_qasm2_parseable(opt_qasm, forbid_cp=True)
        metrics_after = self.metrics(opt_qasm)

        return CircuitOptResult(
            backend=self.name,
            trusted_in_coq=self.trusted_in_coq,
            qasm2=opt_qasm,
            metrics_before=metrics_before,
            metrics_after=metrics_after,
            notes=(
                "Optimized by unverified Python PyZX (full_reduce + extract_circuit + "
                "basic_optimization) with Qiskit Clifford+T expansion (trusted_in_coq=False)."
            ),
        )

    def verify_equiv(
        self,
        qasm2_a: str,
        qasm2_b: str,
        *,
        tol: float = 1e-6,
        check_clean_ancillas: bool = False,
    ) -> CircuitEquivResult:
        zx = _import_pyzx()
        _, _, _, (Operator, _) = _import_qiskit()

        circ_a = _load_qiskit_circuit(qasm2_a, forbid_cp=True)
        circ_b = _load_qiskit_circuit(qasm2_b, forbid_cp=True)
        body_a, measured_a = _strip_measurements(circ_a)
        body_b, measured_b = _strip_measurements(circ_b)

        if circ_a.num_qubits != circ_b.num_qubits:
            return CircuitEquivResult(
                equivalent=False,
                backend=self.name,
                trusted_in_coq=self.trusted_in_coq,
                method="qubit_count_check",
                zx_equivalent=False,
                statevector_equivalent=False,
                details=(
                    f"Qubit count mismatch: {circ_a.num_qubits} vs {circ_b.num_qubits}"
                ),
            )

        zx_a = zx.Circuit.from_qasm(_transpile_to_clifford_t(body_a))
        zx_b = zx.Circuit.from_qasm(_transpile_to_clifford_t(body_b))
        zx_equiv = _zx_miter_is_identity(zx, zx_a, zx_b)

        num_qubits = circ_a.num_qubits
        operator_equiv: bool | None = None
        if not zx_equiv and num_qubits <= MAX_OPERATOR_QUBITS:
            operator_equiv = bool(Operator(body_a).equiv(Operator(body_b)))

        sv_equiv: bool | None = None
        leaked_a: tuple[int, ...] = ()
        leaked_b: tuple[int, ...] = ()
        dist_ok = True
        reasons: list[str] = []

        if bool(measured_a) != bool(measured_b):
            dist_ok = False
            reasons.append("only one circuit has measurements")
        elif num_qubits <= MAX_STATEVECTOR_QUBITS and measured_a and measured_b:
            dist_a = simulate_qasm2_distribution(qasm2_a, max_qubits=MAX_STATEVECTOR_QUBITS)
            dist_b = simulate_qasm2_distribution(qasm2_b, max_qubits=MAX_STATEVECTOR_QUBITS)
            leaked_a = dist_a.leaked_qubits
            leaked_b = dist_b.leaked_qubits
            all_keys = set(dist_a.keys()) | set(dist_b.keys())
            max_err = max((abs(dist_a.get(k, 0.0) - dist_b.get(k, 0.0)) for k in all_keys), default=0.0)
            sv_equiv = max_err <= tol
            if not sv_equiv:
                dist_ok = False
                reasons.append(f"Born-rule output distribution mismatch (max_err={max_err:.3e})")
            if check_clean_ancillas and (leaked_a or leaked_b):
                dist_ok = False
                reasons.append(
                    f"non-zero leaked ancilla qubits: a={list(leaked_a)}, b={list(leaked_b)}"
                )

        unitary_equiv = zx_equiv or bool(operator_equiv)
        if not unitary_equiv:
            if num_qubits <= MAX_OPERATOR_QUBITS:
                reasons.append("unitary mismatch under both PyZX and Qiskit Operator")
            else:
                reasons.append(
                    "PyZX could not establish equivalence (and circuit exceeds operator check limit)"
                )

        if zx_equiv and sv_equiv is not None:
            method = "pyzx_full_reduce+qiskit_statevector"
        elif zx_equiv:
            method = "pyzx_full_reduce"
        elif operator_equiv is not None and sv_equiv is not None:
            method = "qiskit_operator+qiskit_statevector"
        elif operator_equiv is not None:
            method = "qiskit_operator"
        else:
            method = "pyzx_full_reduce"

        equivalent = unitary_equiv and dist_ok
        details = (
            "Unverified Python check passed (trusted_in_coq=False)."
            if equivalent
            else "; ".join(reasons)
        )
        return CircuitEquivResult(
            equivalent=equivalent,
            backend=self.name,
            trusted_in_coq=self.trusted_in_coq,
            method=method,
            zx_equivalent=zx_equiv,
            statevector_equivalent=sv_equiv,
            leaked_qubits_a=leaked_a,
            leaked_qubits_b=leaked_b,
            details=details,
        )


class VOQCBackend(CircuitBackend):
    """Pass 2 seam stub for the Coq-extracted VOQC optimizer (``mlvoqc`` / ``pyvoqc``).

    Planned for future cross-framework comparison against ``PyZXQiskitBackend``
    over the identical OpenQASM 2.0 ``Circuit_0`` output emitted by
    ``spec-validator``. No OCaml, opam, or Coq tooling is bundled in this repo.
    """

    name: str = "voqc"
    trusted_in_coq: bool = True

    _NOT_IMPLEMENTED_MSG = (
        "VOQCBackend (Pass 2 Coq-extracted mlvoqc/pyvoqc comparison backend) is not "
        "implemented in this environment. It is a reserved seam over the identical "
        "OpenQASM 2.0 Circuit_0 output so future evaluations can compare Pass 1 "
        "(PyZXQiskitBackend, trusted_in_coq=False) against Coq-verified VOQC "
        "(trusted_in_coq=True)."
    )

    def available(self) -> bool:
        return (
            importlib.util.find_spec("pyvoqc") is not None
            or importlib.util.find_spec("voqc") is not None
        )

    def metrics(self, qasm2_text: str) -> CircuitMetrics:
        raise NotImplementedError(self._NOT_IMPLEMENTED_MSG)

    def optimize(self, qasm2_text: str) -> CircuitOptResult:
        raise NotImplementedError(self._NOT_IMPLEMENTED_MSG)

    def verify_equiv(self, qasm2_a: str, qasm2_b: str) -> CircuitEquivResult:
        raise NotImplementedError(self._NOT_IMPLEMENTED_MSG)


def get_circuit_backend(name: str = "pyzx") -> CircuitBackend:
    """Instantiate a registered OpenQASM 2.0 ``CircuitBackend`` by name."""
    key = name.strip().lower()
    if key == "pyzx":
        return PyZXQiskitBackend()
    if key == "voqc":
        return VOQCBackend()
    raise ValueError(
        f"Unknown circuit backend {name!r}; expected one of: 'pyzx', 'voqc'"
    )
