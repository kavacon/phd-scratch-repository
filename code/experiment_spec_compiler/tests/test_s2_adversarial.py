"""Adversarial negative tests for Stretch Goal S2 ``vreg`` certification."""

from __future__ import annotations

import unittest

from experiment_spec_compiler.pipeline import PipelineError, compile_to_reg
from experiment_spec_compiler.validator import ParseError, certify_reg, roundtrip_reg


class S2AdversarialTest(unittest.TestCase):
    def _assert_rejected(self, name: str, source: str, pre: str, post: str, bad_reg: str) -> None:
        canon = roundtrip_reg(bad_reg)
        self.assertIn('"vreg.pool"', canon, msg=name)
        res = certify_reg(source, pre, post, bad_reg)
        self.assertFalse(res.certified, f"{name} unexpectedly certified!")
        self.assertIn("REJECTED", res.message)

    def test_malformed_reg_mlir_raises_parse_error(self) -> None:
        src = "a = 0..4; return a;"
        res = compile_to_reg(src)
        with self.assertRaises(ParseError):
            roundtrip_reg('module { "vreg.bogus"() : () -> () }')
        with self.assertRaises(ParseError):
            certify_reg(src, res.mlir_pre, res.mlir_post, 'module { "vreg.bogus"() : () -> () }')

    def test_1bit_too_narrow_overflow_rejected(self) -> None:
        src = "a = 0..4; return a;"
        res = compile_to_reg(src)
        # 0..4 takes values in [0, 3], requiring 3 signed bits; width = 2 with 2 qubits overflows.
        bad_reg = (
            '"builtin.module"() ({\n'
            '  "func.func"() <{function_type = () -> (), sym_name = "main"}> ({\n'
            '    "vreg.pool"() <{qubits = 2 : i64}> : () -> ()\n'
            '    "vreg.prep_dist"() <{qubits = array<i64: 0, 1>, reg = 0 : i64, start = 0 : i64, stop = 4 : i64, width = 2 : i64}> : () -> ()\n'
            '    "vreg.return"() <{reg = 0 : i64}> : () -> ()\n'
            '  }) : () -> ()\n'
            '}) : () -> ()\n'
        )
        self._assert_rejected("narrow_width_overflow", src, res.mlir_pre, res.mlir_post, bad_reg)

    def test_release_after_input_mutation_rejected(self) -> None:
        # Reg 0 computes reg 1, reg 0 is then mutated in place (epoch increments),
        # so releasing reg 1 is irreversible and must be REJECTED.
        src = "a = 0..4; b = a + 1; a += 1; return b;"
        res = compile_to_reg(src)
        bad_reg = (
            '"builtin.module"() ({\n'
            '  "func.func"() <{function_type = () -> (), sym_name = "main"}> ({\n'
            '    "vreg.pool"() <{qubits = 7 : i64}> : () -> ()\n'
            '    "vreg.prep_dist"() <{qubits = array<i64: 0, 1, 2>, reg = 0 : i64, start = 0 : i64, stop = 4 : i64, width = 3 : i64}> : () -> ()\n'
            '    "vreg.prep_const"() <{qubits = array<i64: 3, 4, 5, 6>, reg = 1 : i64, value = 1 : i64, width = 4 : i64}> : () -> ()\n'
            '    "vreg.add_inplace"() <{amount = 0 : i64, target = 1 : i64, width = 4 : i64}> : () -> ()\n'
            '    "vreg.add_const_inplace"() <{amount = 1 : i64, target = 0 : i64, width = 3 : i64}> : () -> ()\n'
            '    "vreg.release"() <{reg = 1 : i64}> : () -> ()\n'
            '    "vreg.return"() <{reg = 0 : i64}> : () -> ()\n'
            '  }) : () -> ()\n'
            '}) : () -> ()\n'
        )
        self._assert_rejected("release_after_input_mutation", src, res.mlir_pre, res.mlir_post, bad_reg)

    def test_entangled_prepared_release_rejected(self) -> None:
        # Reg 0 is prep_dist and reg 1 causally depends on it; releasing reg 0 while reg 1 is live must fail.
        src = "a = 0..4; b = a + 1; return b;"
        res = compile_to_reg(src)
        bad_reg = (
            '"builtin.module"() ({\n'
            '  "func.func"() <{function_type = () -> (), sym_name = "main"}> ({\n'
            '    "vreg.pool"() <{qubits = 7 : i64}> : () -> ()\n'
            '    "vreg.prep_dist"() <{qubits = array<i64: 0, 1, 2>, reg = 0 : i64, start = 0 : i64, stop = 4 : i64, width = 3 : i64}> : () -> ()\n'
            '    "vreg.prep_const"() <{qubits = array<i64: 3, 4, 5, 6>, reg = 1 : i64, value = 1 : i64, width = 4 : i64}> : () -> ()\n'
            '    "vreg.add_inplace"() <{amount = 0 : i64, target = 1 : i64, width = 4 : i64}> : () -> ()\n'
            '    "vreg.release"() <{reg = 0 : i64}> : () -> ()\n'
            '    "vreg.return"() <{reg = 1 : i64}> : () -> ()\n'
            '  }) : () -> ()\n'
            '}) : () -> ()\n'
        )
        self._assert_rejected("entangled_prepared_release", src, res.mlir_pre, res.mlir_post, bad_reg)

    def test_dirty_qubit_reuse_without_release_rejected(self) -> None:
        src = "a = 0..4; b = 0..4; return b;"
        res = compile_to_reg(src)
        # Reg 1 reuses qubits [0, 1, 2] without releasing reg 0 first.
        bad_reg = (
            '"builtin.module"() ({\n'
            '  "func.func"() <{function_type = () -> (), sym_name = "main"}> ({\n'
            '    "vreg.pool"() <{qubits = 3 : i64}> : () -> ()\n'
            '    "vreg.prep_dist"() <{qubits = array<i64: 0, 1, 2>, reg = 0 : i64, start = 0 : i64, stop = 4 : i64, width = 3 : i64}> : () -> ()\n'
            '    "vreg.prep_dist"() <{qubits = array<i64: 0, 1, 2>, reg = 1 : i64, start = 0 : i64, stop = 4 : i64, width = 3 : i64}> : () -> ()\n'
            '    "vreg.return"() <{reg = 1 : i64}> : () -> ()\n'
            '  }) : () -> ()\n'
            '}) : () -> ()\n'
        )
        self._assert_rejected("dirty_qubit_reuse", src, res.mlir_pre, res.mlir_post, bad_reg)

    def test_self_aliasing_add_inplace_rejected(self) -> None:
        src = "a = 0..4; return a + a;"
        res = compile_to_reg(src)
        bad_reg = (
            '"builtin.module"() ({\n'
            '  "func.func"() <{function_type = () -> (), sym_name = "main"}> ({\n'
            '    "vreg.pool"() <{qubits = 4 : i64}> : () -> ()\n'
            '    "vreg.prep_dist"() <{qubits = array<i64: 0, 1, 2, 3>, reg = 0 : i64, start = 0 : i64, stop = 4 : i64, width = 4 : i64}> : () -> ()\n'
            '    "vreg.add_inplace"() <{amount = 0 : i64, target = 0 : i64, width = 4 : i64}> : () -> ()\n'
            '    "vreg.return"() <{reg = 0 : i64}> : () -> ()\n'
            '  }) : () -> ()\n'
            '}) : () -> ()\n'
        )
        self._assert_rejected("self_aliasing_add_inplace", src, res.mlir_pre, res.mlir_post, bad_reg)

    def test_tight_qubit_budget_overflow_fails_pipeline(self) -> None:
        src = "a = 0..8; b = 0..8; return a - b;"
        with self.assertRaises(PipelineError) as ctx:
            compile_to_reg(src, budget=4)
        self.assertIn("budget", str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
