"""Unit and adversarial tests for Stretch Goal S4 OpenQASM 2.0 circuit evaluation."""

from __future__ import annotations

import contextlib
import io
import subprocess
import unittest
from unittest import mock

from experiment_spec_compiler import (
    CircuitBackend,
    CircuitCompileResult,
    CircuitValidationError,
    PyZXQiskitBackend,
    VOQCBackend,
    certify_circuit,
    compile_to_circuit,
    emit_circuit,
    expected_reg_distribution_check,
    get_circuit_backend,
    roundtrip_circuit,
    simulate_qasm2_distribution,
    validate_qasm2_parseable,
)
from experiment_spec_compiler.cli import main as cli_main
from experiment_spec_compiler.pipeline import PipelineError
from experiment_spec_compiler.validator import ParseError


def _cuccaro_maj_lines(c: int, b: int, a: int) -> list[str]:
    return [
        f"cx q[{a}], q[{b}];",
        f"cx q[{a}], q[{c}];",
        f"ccx q[{c}], q[{b}], q[{a}];",
    ]


def _cuccaro_uma_lines(c: int, b: int, a: int) -> list[str]:
    return [
        f"ccx q[{c}], q[{b}], q[{a}];",
        f"cx q[{a}], q[{c}];",
        f"cx q[{c}], q[{b}];",
    ]


def _cuccaro_adder_lines(acc: list[int], add: list[int], carry: int) -> list[str]:
    """Emit a Cuccaro ripple-carry adder ``acc += add (mod 2^n)`` using only {cx, ccx}."""
    n = len(acc)
    carries = [carry, *add[: n - 1]]
    lines: list[str] = []
    for i in range(n - 1):
        lines.extend(_cuccaro_maj_lines(carries[i], acc[i], add[i]))
    lines.append(f"cx q[{add[n - 1]}], q[{acc[n - 1]}];")
    lines.append(f"cx q[{add[n - 2]}], q[{acc[n - 1]}];")
    for i in reversed(range(n - 1)):
        lines.extend(_cuccaro_uma_lines(carries[i], acc[i], add[i]))
    return lines


def _build_pow2_cuccaro_circuit(*, uncompute_temp: bool = True, mutate_gate: bool = False) -> str:
    """Build a 3-bit signed circuit for ``a = 0..2; b = 0..4; return a + b`` with temp uncompute.

    Qubit layout (10 qubits, 0..9):
      - q[0..2]: ``a`` (0..2 -> uniform {0, 1})
      - q[3..5]: ``b`` (0..4 -> uniform {0, 1, 2, 3})
      - q[6..8]: ``res`` (a + b in {0, 1, 2, 3, 4}, copied via temp and returned)
      - q[9]: clean Cuccaro carry scratch qubit
    """
    a = [0, 1, 2]
    b = [3, 4, 5]
    res = [6, 7, 8]
    carry = 9

    lines = [
        "OPENQASM 2.0;",
        'include "qelib1.inc";',
        "qreg q[10];",
        "creg result[3];",
        # Prepare a in 0..2 and b in 0..4.
        "h q[0];",
        "h q[3];",
        "h q[4];",
        # Compute res = a + b using Cuccaro adder (out-of-place copy + add).
        *[f"cx q[{src}], q[{dst}];" for src, dst in zip(a, res)],
        *_cuccaro_adder_lines(res, b, carry),
    ]
    if mutate_gate:
        lines.append(f"cx q[{a[2]}], q[{res[0]}];")
    if uncompute_temp:
        # Reverse a temporary entangling copy on q[0] -> q[1] (simulating vreg.release inverse).
        lines.append("cx q[0], q[1];")
        lines.append("cx q[0], q[1];")
    else:
        # Omit inverse uncomputation, leaving ancilla q[1] entangled / non-zero.
        lines.append("cx q[0], q[1];")

    for bit_idx, qubit_idx in enumerate(res):
        lines.append(f"measure q[{qubit_idx}] -> result[{bit_idx}];")
    return "\n".join(lines) + "\n"


def _build_frozen_subset_circuit() -> str:
    """Exercise every gate in the frozen CircuitSyntax OpenQASM 2.0 subset (zero cp)."""
    return "\n".join(
        [
            "OPENQASM 2.0;",
            'include "qelib1.inc";',
            "qreg q[3];",
            "creg result[2];",
            "x q[0];",
            "z q[0];",
            "h q[1];",
            "s q[1];",
            "sdg q[1];",
            "t q[1];",
            "tdg q[1];",
            "cx q[1], q[2];",
            "ch q[1], q[2];",
            "ccx q[0], q[1], q[2];",
            "ry(1/2) q[0];",
            "rz(-1/2) q[1];",
            "measure q[0] -> result[0];",
            "measure q[1] -> result[1];",
        ]
    ) + "\n"


def _build_release_uncompute_pair() -> tuple[str, str]:
    """Return a clean uncomputed circuit and an identical circuit missing its release inverse."""
    base = [
        "OPENQASM 2.0;",
        'include "qelib1.inc";',
        "qreg q[5];",
        "creg result[3];",
        # Prepare a in 0..2 on q[0], copy to temp q[3], compute b = a + 1 on q[0..2] with carry q[4].
        "h q[0];",
        "cx q[0], q[3];",
        # Flip temp q[3] into a non-zero ancilla unless uncomputed.
        "x q[3];",
    ]
    uncompute = [
        "x q[3];",
        "cx q[0], q[3];",
    ]
    measures = [
        "measure q[0] -> result[0];",
        "measure q[1] -> result[1];",
        "measure q[2] -> result[2];",
    ]
    clean = "\n".join([*base, *uncompute, *measures]) + "\n"
    leaked = "\n".join([*base, *measures]) + "\n"
    return clean, leaked


class S4PyZXQiskitBackendTest(unittest.TestCase):
    def setUp(self) -> None:
        self.backend = get_circuit_backend("pyzx")

    def test_backend_metadata_and_frozen_subset_roundtrip(self) -> None:
        self.assertIsInstance(self.backend, CircuitBackend)
        self.assertIsInstance(self.backend, PyZXQiskitBackend)
        self.assertEqual(self.backend.name, "pyzx")
        self.assertFalse(self.backend.trusted_in_coq)
        self.assertTrue(self.backend.available())

        qasm = _build_frozen_subset_circuit()
        validate_qasm2_parseable(qasm)

        metrics = self.backend.metrics(qasm)
        self.assertEqual(metrics.qubits, 3)
        self.assertEqual(metrics.measurements, 2)
        self.assertGreater(metrics.total_gates, 0)
        self.assertGreaterEqual(metrics.two_qubit_gates, 3)
        self.assertEqual(metrics.t_gates, 9)  # t + tdg + 7 * ccx
        self.assertGreater(metrics.depth, 0)
        self.assertIn("ccx", metrics.ops)
        self.assertIn("ch", metrics.ops)
        self.assertIn("ry", metrics.ops)
        self.assertIn("rz", metrics.ops)

        opt = self.backend.optimize(qasm)
        self.assertEqual(opt.backend, "pyzx")
        self.assertFalse(opt.trusted_in_coq)
        self.assertNotIn("cp ", opt.qasm2)
        self.assertNotIn("cp(", opt.qasm2)
        self.assertIn("creg result[2];", opt.qasm2)
        self.assertEqual(opt.metrics_after.measurements, 2)
        validate_qasm2_parseable(opt.qasm2)

        equiv = self.backend.verify_equiv(qasm, opt.qasm2)
        self.assertTrue(equiv.equivalent, equiv.details)
        self.assertFalse(equiv.trusted_in_coq)
        # q[2] is an unmeasured register qubit in the frozen-subset unitary test.
        self.assertIn(2, equiv.leaked_qubits_a)
        self.assertEqual(equiv.leaked_qubits_a, equiv.leaked_qubits_b)

    def test_exact_pow2_cuccaro_adder_metrics_optimize_and_equiv(self) -> None:
        # 1) Clean-ancilla Cuccaro adder: a in 0..4 (uniform {0..3}), c = 2 loaded into
        #    ancilla q[3..5], out-of-place res = a + c, then both c and a uncomputed to |0>.
        clean_qasm = "\n".join(
            [
                "OPENQASM 2.0;",
                'include "qelib1.inc";',
                "qreg q[10];",
                "creg result[3];",
                "h q[0];",
                "h q[1];",
                "x q[4];",  # c = 2
                "cx q[0], q[6];",
                "cx q[1], q[7];",
                "cx q[2], q[8];",
                *_cuccaro_adder_lines([6, 7, 8], [3, 4, 5], 9),
                # Uncompute a: |a, c, a+c> -> |a+c, c, a+c> -> |0, c, a+c>, then uncompute c -> |0>.
                *_cuccaro_adder_lines([0, 1, 2], [3, 4, 5], 9),
                "cx q[6], q[0];",
                "cx q[7], q[1];",
                "cx q[8], q[2];",
                "x q[4];",
                "measure q[6] -> result[0];",
                "measure q[7] -> result[1];",
                "measure q[8] -> result[2];",
            ]
        ) + "\n"
        validate_qasm2_parseable(clean_qasm)
        clean_expected = {2: 0.25, 3: 0.25, -4: 0.25, -3: 0.25}
        clean_check = expected_reg_distribution_check(clean_qasm, clean_expected)
        self.assertTrue(clean_check.matches, clean_check.details)
        self.assertEqual(clean_check.leaked_qubits, ())

        clean_opt = self.backend.optimize(clean_qasm)
        self.assertFalse(clean_opt.trusted_in_coq)
        self.assertEqual(clean_opt.metrics_before.qubits, 10)
        self.assertEqual(clean_opt.metrics_after.qubits, 10)
        self.assertLessEqual(clean_opt.metrics_after.t_gates, clean_opt.metrics_before.t_gates)
        self.assertNotIn("cp ", clean_opt.qasm2)
        clean_equiv = self.backend.verify_equiv(
            clean_qasm, clean_opt.qasm2, check_clean_ancillas=True
        )
        self.assertTrue(clean_equiv.equivalent, clean_equiv.details)
        self.assertEqual(clean_equiv.leaked_qubits_a, ())
        self.assertEqual(clean_equiv.leaked_qubits_b, ())

        # 2) Entangled input Cuccaro adder: a = 0..2, b = 0..4, return a + b (inputs remain
        #    entangled with output; Born-rule marginal matches convolution {0..4}).
        qasm = _build_pow2_cuccaro_circuit(uncompute_temp=True)
        validate_qasm2_parseable(qasm)

        # In 3-bit signed two's complement ([-4, 3]), 1 + 3 = 4 wraps to -4 (100).
        expected = {-4: 1 / 8, 0: 1 / 8, 1: 2 / 8, 2: 2 / 8, 3: 2 / 8}
        dist = simulate_qasm2_distribution(qasm)
        self.assertIsInstance(dist, dict)
        self.assertEqual(dist.measured_qubits, (6, 7, 8))
        # Carry scratch qubit q[9] and uncomputed temp qubits q[1], q[2], q[5] must be clean.
        self.assertNotIn(9, dist.leaked_qubits)
        self.assertNotIn(1, dist.leaked_qubits)

        check = expected_reg_distribution_check(qasm, expected, require_clean_ancillas=False)
        self.assertTrue(check.matches, check.details)

        opt = self.backend.optimize(qasm)
        opt_check = expected_reg_distribution_check(opt.qasm2, expected, require_clean_ancillas=False)
        self.assertTrue(opt_check.matches, opt_check.details)

        equiv = self.backend.verify_equiv(qasm, opt.qasm2)
        self.assertTrue(equiv.equivalent, equiv.details)

    def test_signed_twos_complement_negative_distribution(self) -> None:
        # 3-bit signed: prepare -2..2 = {-2, -1, 0, 1} by H on q[0..1], then add -2 mod 8.
        # Mapping: 000 -> 110 (-2), 001 -> 111 (-1), 010 -> 000 (0), 011 -> 001 (1).
        qasm = "\n".join(
            [
                "OPENQASM 2.0;",
                'include "qelib1.inc";',
                "qreg q[3];",
                "creg result[3];",
                "h q[0];",
                "h q[1];",
                "x q[1];",
                "cx q[1], q[2];",
                "measure q[0] -> result[0];",
                "measure q[1] -> result[1];",
                "measure q[2] -> result[2];",
            ]
        ) + "\n"
        check = expected_reg_distribution_check(
            qasm, {-2: 0.25, -1: 0.25, 0: 0.25, 1: 0.25}
        )
        self.assertTrue(check.matches, check.details)
        self.assertEqual(check.leaked_qubits, ())

    def test_adversarial_missing_uncomputation_reports_leaked_qubits(self) -> None:
        clean, leaked = _build_release_uncompute_pair()
        clean_dist = simulate_qasm2_distribution(clean)
        self.assertEqual(clean_dist.leaked_qubits, ())

        leaked_dist = simulate_qasm2_distribution(leaked)
        self.assertIn(3, leaked_dist.leaked_qubits)

        check = expected_reg_distribution_check(
            leaked, {0: 0.5, 1: 0.5}, require_clean_ancillas=True
        )
        self.assertFalse(check.matches)
        self.assertIn(3, check.leaked_qubits)

        # Cuccaro adder missing inverse uncomputation on q[1].
        adder_leaked = _build_pow2_cuccaro_circuit(uncompute_temp=False)
        adder_dist = simulate_qasm2_distribution(adder_leaked)
        self.assertIn(1, adder_dist.leaked_qubits)

        equiv = self.backend.verify_equiv(adder_leaked, adder_leaked, check_clean_ancillas=True)
        self.assertFalse(equiv.equivalent)
        self.assertIn(1, equiv.leaked_qubits_a)

    def test_adversarial_mutated_gate_fails_verify_equiv(self) -> None:
        orig = "\n".join(
            [
                "OPENQASM 2.0;",
                'include "qelib1.inc";',
                "qreg q[3];",
                "creg result[2];",
                "h q[0];",
                "cx q[0], q[1];",
                "ccx q[0], q[1], q[2];",
                "measure q[0] -> result[0];",
                "measure q[1] -> result[1];",
            ]
        ) + "\n"
        # Mutate a controlled gate whose control is |0> on |000>, testing unitary sensitivity.
        mutated_zero_invariant = orig.replace("qreg q[3];", "qreg q[3];").replace(
            "ccx q[0], q[1], q[2];",
            "ccx q[0], q[1], q[2];\ncx q[2], q[0];",
        )
        # First verify on clean non-leaking 2-qubit pair (unitary-only).
        clean_a = "\n".join(
            [
                "OPENQASM 2.0;",
                'include "qelib1.inc";',
                "qreg q[2];",
                "cx q[0], q[1];",
                "t q[0];",
            ]
        ) + "\n"
        clean_b = clean_a.replace("t q[0];", "tdg q[0];")
        res_ab = self.backend.verify_equiv(clean_a, clean_b)
        self.assertFalse(res_ab.equivalent)
        self.assertFalse(res_ab.zx_equivalent)

        # Control on |0> leaves |00> state identical, but unitary differs -> must fail!
        inv_a = "\n".join(
            [
                "OPENQASM 2.0;",
                'include "qelib1.inc";',
                "qreg q[2];",
                "cx q[0], q[1];",
            ]
        ) + "\n"
        inv_b = "\n".join(
            [
                "OPENQASM 2.0;",
                'include "qelib1.inc";',
                "qreg q[2];",
            ]
        ) + "\n"
        res_inv = self.backend.verify_equiv(inv_a, inv_b)
        self.assertFalse(res_inv.equivalent)
        self.assertFalse(res_inv.zx_equivalent)

        res_mut = self.backend.verify_equiv(orig, mutated_zero_invariant)
        self.assertFalse(res_mut.equivalent)

    def test_adversarial_malformed_openqasm_raises_clean_error(self) -> None:
        bad_inputs = [
            "",
            "not valid qasm at all",
            'OPENQASM 2.0;\ninclude "qelib1.inc";\nqreg q[2];\ncp(0.5) q[0], q[1];\n',
            'OPENQASM 2.0;\ninclude "qelib1.inc";\nqreg q[1];\ncreg result[1];\nmeasure q[0] -> result[0];\nx q[0];\n',
        ]
        for bad in bad_inputs:
            with self.subTest(bad=bad[:40]):
                with self.assertRaises(CircuitValidationError):
                    validate_qasm2_parseable(bad)
                with self.assertRaises(CircuitValidationError):
                    self.backend.metrics(bad)


class S4VOQCStubAndSelectionTest(unittest.TestCase):
    def test_voqc_stub_metadata_and_not_implemented(self) -> None:
        backend = get_circuit_backend("voqc")
        self.assertIsInstance(backend, VOQCBackend)
        self.assertEqual(backend.name, "voqc")
        self.assertTrue(backend.trusted_in_coq)
        self.assertFalse(backend.available())

        qasm = _build_frozen_subset_circuit()
        for fn in (
            lambda: backend.metrics(qasm),
            lambda: backend.optimize(qasm),
            lambda: backend.verify_equiv(qasm, qasm),
        ):
            with self.assertRaises(NotImplementedError) as ctx:
                fn()
            self.assertIn("mlvoqc", str(ctx.exception))
            self.assertIn("OpenQASM 2.0", str(ctx.exception))

    def test_unknown_backend_rejected(self) -> None:
        with self.assertRaises(ValueError):
            get_circuit_backend("nonexistent_backend")


class S4ValidatorAndPipelineContractTest(unittest.TestCase):
    def _mock_proc(self, returncode: int, stdout: str = "", stderr: str = ""):
        return subprocess.CompletedProcess(
            args=["spec-validator"],
            returncode=returncode,
            stdout=stdout,
            stderr=stderr,
        )

    def test_validator_circuit_cli_flags_and_errors(self) -> None:
        qasm = _build_frozen_subset_circuit()
        with mock.patch("experiment_spec_compiler.validator.run_validator_cli") as run_cli:
            run_cli.return_value = self._mock_proc(0, stdout=qasm)
            self.assertEqual(emit_circuit("reg_text"), qasm)
            run_cli.assert_called_with(["--emit-circuit", "-"], stdin="reg_text", validator_bin=None)

            run_cli.return_value = self._mock_proc(0, stdout=qasm)
            self.assertEqual(roundtrip_circuit(qasm), qasm)
            run_cli.assert_called_with(["--roundtrip-circuit", "-"], stdin=qasm, validator_bin=None)

            run_cli.return_value = self._mock_proc(2, stdout="PARSE_ERROR: bad qasm\n")
            with self.assertRaises(ParseError):
                roundtrip_circuit("broken")

            run_cli.return_value = self._mock_proc(0, stdout="CERTIFIED\n")
            cert_ok = certify_circuit("src", "pre", "post", "reg", qasm)
            self.assertTrue(cert_ok.certified)
            called_args = run_cli.call_args.args[0]
            self.assertEqual(called_args[0], "--certify-circuit")
            self.assertEqual(len(called_args), 6)

            run_cli.return_value = self._mock_proc(1, stdout="REJECTED: mismatch\n")
            cert_bad = certify_circuit("src", "pre", "post", "reg", qasm)
            self.assertFalse(cert_bad.certified)
            self.assertIn("mismatch", cert_bad.message)

    def test_pipeline_compile_to_circuit_and_cli_flags(self) -> None:
        from experiment_spec_compiler.pipeline import RegCompileResult

        qasm = _build_pow2_cuccaro_circuit(uncompute_temp=True)
        fake_reg = RegCompileResult(
            passes=("mem2reg",),
            reg_passes=("vdist-to-vreg",),
            mlir_pre="pre",
            mlir_post="post",
            mlir_reg="reg",
        )
        with (
            mock.patch("experiment_spec_compiler.pipeline.compile_to_reg", return_value=fake_reg),
            mock.patch("experiment_spec_compiler.pipeline.emit_circuit", return_value=qasm),
            mock.patch("experiment_spec_compiler.pipeline.roundtrip_circuit", return_value=qasm),
        ):
            res = compile_to_circuit("a = 0..2; return a;", optimize_circuit=True, circuit_backend="pyzx")
            self.assertIsInstance(res, CircuitCompileResult)
            self.assertEqual(res.circuit_backend, "pyzx")
            self.assertFalse(res.circuit_trusted_in_coq)
            self.assertIsNotNone(res.optimized_qasm2)
            self.assertIsNotNone(res.metrics)
            self.assertIsNotNone(res.opt_metrics)
            self.assertIsNotNone(res.equiv)
            self.assertTrue(res.equiv.equivalent)

            # Requesting VOQC optimization raises clean NotImplementedError.
            with self.assertRaises(NotImplementedError):
                compile_to_circuit("a = 0..2; return a;", optimize_circuit=True, circuit_backend="voqc")

            # CLI --circuit --optimize-circuit --certify prints sections and returns 0 when certified.
            cert_ok = mock.Mock(certified=True, message="CERTIFIED")
            stdout_buf = io.StringIO()
            with (
                mock.patch("experiment_spec_compiler.cli.compile_to_circuit", return_value=res),
                mock.patch("experiment_spec_compiler.cli.certify_circuit", return_value=cert_ok),
                contextlib.redirect_stdout(stdout_buf),
            ):
                rc = cli_main(["--source", "a = 0..2; return a;", "--circuit", "--optimize-circuit", "--certify"])
            self.assertEqual(rc, 0)
            out = stdout_buf.getvalue()
            self.assertIn("=== Circuit (OpenQASM 2.0) ===", out)
            self.assertIn("=== Optimized Circuit (pyzx, trusted_in_coq=False) ===", out)
            self.assertIn("=== Certification: CERTIFIED ===", out)

            # CLI surfaces NotImplementedError cleanly with exit code 1 for voqc optimization.
            stderr_buf = io.StringIO()
            with (
                mock.patch("experiment_spec_compiler.cli.compile_to_circuit", side_effect=NotImplementedError("voqc stub")),
                contextlib.redirect_stderr(stderr_buf),
            ):
                rc = cli_main(
                    [
                        "--source",
                        "a = 0..2; return a;",
                        "--circuit",
                        "--circuit-backend",
                        "voqc",
                        "--optimize-circuit",
                    ]
                )
            self.assertEqual(rc, 1)
            self.assertIn("voqc stub", stderr_buf.getvalue())

        # Pipeline raises PipelineError if optimizer returns non-equivalent circuit.
        bad_equiv = mock.Mock(equivalent=False, details="unitary mismatch")
        bad_opt = mock.Mock(qasm2=qasm, metrics_before=None, metrics_after=None)
        fake_backend = mock.Mock(
            name="pyzx",
            trusted_in_coq=False,
            available=mock.Mock(return_value=True),
            optimize=mock.Mock(return_value=bad_opt),
            verify_equiv=mock.Mock(return_value=bad_equiv),
        )
        fake_backend.name = "pyzx"
        with (
            mock.patch("experiment_spec_compiler.pipeline.get_circuit_backend", return_value=fake_backend),
            mock.patch("experiment_spec_compiler.pipeline.compile_to_reg", return_value=fake_reg),
            mock.patch("experiment_spec_compiler.pipeline.emit_circuit", return_value=qasm),
            mock.patch("experiment_spec_compiler.pipeline.roundtrip_circuit", return_value=qasm),
        ):
            with self.assertRaises(PipelineError):
                compile_to_circuit("a = 0..2; return a;", optimize_circuit=True)


def run_live_validator_s4_smoke() -> bool:
    """Optional live smoke helper for coordinator once ``spec-validator`` advertises ``--emit-circuit``."""
    from experiment_spec_compiler.validator import find_validator_binary

    binary = find_validator_binary()
    proc = subprocess.run([str(binary), "--help"], text=True, capture_output=True, check=False)
    help_text = (proc.stdout or "") + (proc.stderr or "")
    if "--emit-circuit" not in help_text:
        return False

    res = compile_to_circuit("a = 0..2; b = 0..4; return a + b;", optimize_circuit=True)
    canon = roundtrip_circuit(res.qasm2)
    assert canon == res.qasm2.rstrip() + "\n"
    cert = certify_circuit("a = 0..2; b = 0..4; return a + b;", res.mlir_pre, res.mlir_post, res.mlir_reg, res.qasm2)
    assert cert.certified, cert.message
    check = expected_reg_distribution_check(
        res.qasm2, {0: 1 / 8, 1: 2 / 8, 2: 2 / 8, 3: 2 / 8, 4: 1 / 8}
    )
    assert check.matches, check.details
    assert res.equiv is not None and res.equiv.equivalent, res.equiv
    return True


class S4LiveValidatorIntegrationTest(unittest.TestCase):
    """Unconditional end-to-end tests against the live ``spec-validator`` & ``spec-compiler-opt`` binaries."""

    def test_live_pow2_add_certify_and_pyzx_verify(self) -> None:
        source = "a = 0..2; b = 0..4; return a + b;"
        res = compile_to_circuit(source, optimize_circuit=True, circuit_backend="pyzx")
        canon = roundtrip_circuit(res.qasm2)
        self.assertEqual(canon, res.qasm2.rstrip() + "\n")
        self.assertNotIn("cp(", res.qasm2)

        cert = certify_circuit(source, res.mlir_pre, res.mlir_post, res.mlir_reg, res.qasm2)
        self.assertTrue(cert.certified, cert.message)

        # Input RV qubits [4, 5] stay entangled with the output marginal; all scratch/carry/tmp qubits stay |0>.
        check = expected_reg_distribution_check(
            res.qasm2,
            {0: 1 / 8, 1: 2 / 8, 2: 2 / 8, 3: 2 / 8, 4: 1 / 8},
            require_clean_ancillas=False,
        )
        self.assertTrue(check.matches, check.details)
        self.assertEqual(check.leaked_qubits, (4, 5))
        self.assertIsNotNone(res.equiv)
        self.assertTrue(res.equiv.equivalent, res.equiv.details)

    def test_live_signed_sub_negative_distribution_and_certify(self) -> None:
        source = "a = 0..2; b = 0..4; return a - b;"
        res = compile_to_circuit(source, optimize_circuit=False, circuit_backend="pyzx")
        cert = certify_circuit(source, res.mlir_pre, res.mlir_post, res.mlir_reg, res.qasm2)
        self.assertTrue(cert.certified, cert.message)

        # Input RV qubits [3, 4] stay entangled with the output marginal; all scratch/carry/tmp qubits stay |0>.
        check = expected_reg_distribution_check(
            res.qasm2,
            {-3: 1 / 8, -2: 2 / 8, -1: 2 / 8, 0: 2 / 8, 1: 1 / 8},
            require_clean_ancillas=False,
        )
        self.assertTrue(check.matches, check.details)
        self.assertEqual(check.leaked_qubits, (3, 4))

    def test_live_adversarial_mutated_circuit_rejected(self) -> None:
        source = "a = 0..2; b = 0..4; return a + b;"
        res = compile_to_circuit(source, optimize_circuit=False, circuit_backend="pyzx")
        mutated = res.qasm2.replace("h q[0];", "x q[0];", 1)
        self.assertNotEqual(mutated, res.qasm2)
        cert = certify_circuit(source, res.mlir_pre, res.mlir_post, res.mlir_reg, mutated)
        self.assertFalse(cert.certified, "mutated OpenQASM must be rejected by spec-validator")


if __name__ == "__main__":
    unittest.main()
