"""Fast deterministic smoke tests for ``experiment_spec_compiler.benchmarks``."""

from __future__ import annotations

import json
from pathlib import Path
import tempfile
import unittest

from experiment_spec_compiler.benchmarks import (
    E2_BENCHMARKS,
    E3_BENCHMARKS,
    _count_c_style_lines,
    _count_isabelle_lines,
    _count_python_lines,
    _count_sml_lines,
    render_markdown,
    run_e1,
    run_e2,
    run_e3,
    run_e4,
    synthesize_bennett_qasm2,
)
from experiment_spec_compiler.circuit_eval import (
    PyZXQiskitBackend,
    get_circuit_backend,
    simulate_qasm2_distribution,
)
from experiment_spec_compiler.pipeline import find_opt_binary
from experiment_spec_compiler.validator import find_validator_binary


class BenchmarksUnitTest(unittest.TestCase):
    def test_loc_counters_strip_comments_and_blanks(self) -> None:
        isa_src = (
            "theory Demo imports Main begin\n"
            "(* block\n"
            "   comment *)\n"
            "section \\<open>Title\\<close>\n"
            "text \\<open>\n"
            "  prose\n"
            "\\<close>\n"
            "definition foo :: nat where \"foo = 1\"\n"
            "lemma bar: \"foo = 1\"\n"
            "  by simp\n"
            "end\n"
        )
        isa_counts = _count_isabelle_lines(isa_src)
        self.assertEqual(isa_counts["raw_loc"], 11)
        self.assertEqual(isa_counts["code_loc"], 5)
        self.assertEqual(isa_counts["spec_loc"], 1)
        self.assertEqual(isa_counts["proof_loc"], 2)

        cpp_counts = _count_c_style_lines(
            "// line comment\n/* block\ncomment */\nint x = 1;\n\nreturn x;\n"
        )
        self.assertEqual(cpp_counts, {"raw_loc": 6, "code_loc": 2})

        sml_counts = _count_sml_lines("(* note *)\nval x = 1\n\n(* multi\nline *)\nval y = x\n")
        self.assertEqual(sml_counts, {"raw_loc": 6, "code_loc": 2})

        py_counts = _count_python_lines(
            '"""Module doc.\n\nMore doc.\n"""\n# comment\nx = 1\n\nreturn x\n'
        )
        self.assertEqual(py_counts, {"raw_loc": 8, "code_loc": 2})

    def test_bennett_synthesis_preserves_rv_h_and_uncomputes_temp(self) -> None:
        qasm = (
            "OPENQASM 2.0;\n"
            'include "qelib1.inc";\n'
            "qreg q[4];\n"
            "creg result[2];\n"
            "h q[0];\n"
            "cx q[0], q[1];\n"
            "cx q[0], q[2];\n"
            "measure q[1] -> result[0];\n"
            "measure q[3] -> result[1];\n"
        )
        benn, rv_h = synthesize_bennett_qasm2(qasm)
        self.assertEqual(rv_h, [0])
        self.assertIn("qreg q[6];", benn)
        self.assertIn("creg result[2];", benn)
        self.assertIn("measure q[4] -> result[0];", benn)
        self.assertIn("measure q[5] -> result[1];", benn)

        orig_sim = simulate_qasm2_distribution(qasm)
        benn_sim = simulate_qasm2_distribution(benn)
        self.assertIn(2, orig_sim.leaked_qubits)
        self.assertEqual(benn_sim.leaked_qubits, (0,))
        self.assertEqual(dict(orig_sim), dict(benn_sim))

    def test_e4_audit_schema_and_counts(self) -> None:
        e4 = run_e4()
        self.assertEqual(len(e4["isabelle_groups"]), 6)
        totals = e4["isabelle_totals"]
        self.assertGreater(totals["raw_loc"], totals["code_loc"])
        self.assertGreater(totals["spec_loc"], 0)
        self.assertGreater(totals["proof_loc"], 0)
        self.assertAlmostEqual(
            totals["proof_to_spec_ratio"],
            round(totals["proof_loc"] / totals["spec_loc"], 3),
            places=3,
        )
        self.assertEqual(e4["observed_validator_build"]["elapsed"], "0:02:36")
        self.assertFalse(e4["openqasm2_cross_tool_seam"]["pass_1"]["trusted_in_coq"])
        self.assertTrue(e4["openqasm2_cross_tool_seam"]["pass_2"]["trusted_in_coq"])
        self.assertEqual(e4["openqasm2_cross_tool_seam"]["pass_2"]["status"], "stub")

    def test_live_small_e1_e2_e3_and_markdown_render(self) -> None:
        opt_bin = find_opt_binary()
        validator_bin = find_validator_binary()
        backend = get_circuit_backend("pyzx")
        self.assertIsInstance(backend, PyZXQiskitBackend)

        e1 = run_e1(
            opt_bin=opt_bin,
            validator_bin=validator_bin,
            backend=backend,
            widths=(3, 6),
            depths=(1,),
            opt_cap=12,
            equiv_cap=12,
            timeout_sec=20.0,
        )
        self.assertEqual(len(e1["width_sweep"]), 2)
        for row in e1["width_sweep"]:
            self.assertTrue(row["exact_target_width_match"])
            self.assertTrue(row["certify_reg_certified"])
            self.assertTrue(row["certify_circuit_certified"])
        self.assertEqual(e1["width_sweep"][1]["pyzx_opt"]["status"], "skipped_cap")

        e2_subset = [b for b in E2_BENCHMARKS if b[0] == "indep_draw"]
        e2 = run_e2(
            opt_bin=opt_bin,
            validator_bin=validator_bin,
            backend=backend,
            benchmarks=e2_subset,
            opt_cap=12,
            equiv_cap=12,
            timeout_sec=20.0,
        )
        self.assertEqual(len(e2["benchmarks"]), 1)
        cells = e2["benchmarks"][0]["cells"]
        self.assertEqual(
            set(cells.keys()),
            {"pre_off_pyzx_off", "pre_off_pyzx_on", "pre_on_pyzx_off", "pre_on_pyzx_on"},
        )
        self.assertTrue(cells["pre_on_pyzx_on"]["certified"])
        self.assertTrue(cells["pre_on_pyzx_on"]["equiv_ok"])
        self.assertTrue(e2["interval_narrowing_synthetic_comparison"]["synthetic_wide_certify_reg"])

        e3_subset = [b for b in E3_BENCHMARKS if b[0] == "rel1_small_11q"]
        e3 = run_e3(
            opt_bin=opt_bin,
            validator_bin=validator_bin,
            backend=backend,
            benchmarks=e3_subset,
            opt_cap=14,
            equiv_cap=14,
            timeout_sec=20.0,
        )
        regimes = e3["benchmarks"][0]["regimes"]
        self.assertEqual(regimes["regime_0_no_release"]["garbage_leaked_qubits"], [0])
        self.assertEqual(regimes["regime_1_bennett"]["garbage_leaked_qubits"], [])
        self.assertTrue(regimes["regime_1_bennett"]["matches_regime_0_dist"])
        self.assertEqual(regimes["regime_2_eager_pyzx_off"]["garbage_leaked_qubits"], [])
        self.assertTrue(regimes["regime_2_eager_pyzx_off"]["certified"])

        e4 = run_e4()
        results = {
            "metadata": {"timestamp_utc": "2026-12-26T00:00:00Z"},
            "e1": e1,
            "e2": e2,
            "e3": e3,
            "e4": e4,
        }
        md = render_markdown(results)
        self.assertIn("## E1: Bitwidth & Depth Scaling", md)
        self.assertIn("## E2: 2x2 Pre-Circuit vs Post-Circuit Rewrite Ablation", md)
        self.assertIn("## E3: Quantum-Implicitness Uncomputation Regimes", md)
        self.assertIn("## E4: Static Formal Proof & TCB Audit", md)
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "out.json"
            p.write_text(json.dumps(results), encoding="utf-8")
            parsed = json.loads(p.read_text(encoding="utf-8"))
            self.assertEqual(set(parsed.keys()), {"metadata", "e1", "e2", "e3", "e4"})


if __name__ == "__main__":
    unittest.main()
