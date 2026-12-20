"""End-to-end tests for Stretch Goal S2 finite-width ``vreg`` lowering and certification."""

from __future__ import annotations

import re
import unittest

from experiment_spec_compiler.pipeline import PipelineError, compile_to_reg
from experiment_spec_compiler.validator import certify_reg, roundtrip_reg


def _parse_pool_qubits(mlir_reg: str) -> int:
    match = re.search(r'"vreg\.pool"\(\) <\{qubits = (\d+) : i64\}>', mlir_reg)
    assert match is not None, f"Missing vreg.pool in:\n{mlir_reg}"
    return int(match.group(1))


class S2RegisterLoweringTest(unittest.TestCase):
    def _assert_certified_reg(self, source: str, **kwargs: object):
        res = compile_to_reg(source, **kwargs)
        canon_reg = roundtrip_reg(res.mlir_reg)
        self.assertEqual(canon_reg, res.mlir_reg.rstrip() + "\n")
        self.assertEqual(roundtrip_reg(canon_reg), canon_reg)
        cert = certify_reg(source, res.mlir_pre, res.mlir_post, res.mlir_reg)
        self.assertTrue(cert.certified, f"Certification failed for {source!r}: {cert.message}")
        return res

    def test_interval_bitwidth_and_signed_negative_ranges(self) -> None:
        # 0..4 takes values in [0, 3] -> fits in 3 signed bits ([-4, 3]).
        small = self._assert_certified_reg("a = 0..4; return a;")
        self.assertIn("width = 3 : i64", small.mlir_reg)

        # -8..8 takes values in [-8, 7] -> fits in 4 signed bits ([-8, 7]).
        neg = self._assert_certified_reg("a = -8..8; return a;")
        self.assertIn("width = 4 : i64", neg.mlir_reg)

        # (0..8) * (0..8) spans [0, 49] -> fits in 7 signed bits ([-64, 63]).
        mul = self._assert_certified_reg("a = 0..8; b = 0..8; return a * b;")
        self.assertIn('"vreg.mul"', mul.mlir_reg)
        self.assertIn("width = 7 : i64", mul.mlir_reg)

    def test_linear_inplace_const_immediate_and_self_alias_guard(self) -> None:
        # Last-use constant addition folds into vreg.add_const_inplace (even for 1 + a via Commutative).
        const_inplace = self._assert_certified_reg("a = 0..4; return 1 + a;", rewrites=True)
        self.assertIn('"vreg.add_const_inplace"', const_inplace.mlir_reg)

        sub_inplace = self._assert_certified_reg("a = 0..8; b = 0..4; return a - b;")
        self.assertIn('"vreg.sub_inplace"', sub_inplace.mlir_reg)

        # Self-addition a + a cannot alias target == amount in-place; must stay out-of-place vreg.add.
        self_add = self._assert_certified_reg("a = 0..4; return a + a;")
        self.assertIn('"vreg.add"', self_add.mlir_reg)
        self.assertNotIn('"vreg.add_inplace"', self_add.mlir_reg)

    def test_vector_scalarization_to_vreg(self) -> None:
        src = "a = 0..4; b = 0..8; return [a, 1] * [b, 2];"
        res = self._assert_certified_reg(src, rewrites=True)
        self.assertIn('"vreg.mul"', res.mlir_reg)
        self.assertNotIn('"vdist.', res.mlir_reg)

    def test_eager_release_and_qubit_pool_reuse(self) -> None:
        # Keeping `a` live to the return forces `b = a + 1` out-of-place into its own
        # derived register, which can then be reversibly released after `c = b * 2`
        # so `d = 0..8` reuses its qubits cleanly.
        src = "a = 0..3; b = a + 1; c = b * 2; d = 0..8; return (c + d) + a;"
        lazy_res = self._assert_certified_reg(src, strategy="lazy")
        eager_res = self._assert_certified_reg(src, strategy="eager")
        self.assertIn('"vreg.release"', eager_res.mlir_reg)

        no_budget_pool = _parse_pool_qubits(lazy_res.mlir_reg)
        eager_pool = _parse_pool_qubits(eager_res.mlir_reg)
        self.assertLess(eager_pool, no_budget_pool)

        # Lazy strategy also releases under a tight budget matching the reused pool size.
        tight_lazy = self._assert_certified_reg(src, strategy="lazy", budget=eager_pool)
        self.assertIn('"vreg.release"', tight_lazy.mlir_reg)
        self.assertLessEqual(_parse_pool_qubits(tight_lazy.mlir_reg), eager_pool)

    def test_rejects_fractional_constants_and_division_cleanly(self) -> None:
        for src in ("return 1.5;", "a = 0..4; return 1 / a;"):
            with self.subTest(source=src):
                with self.assertRaises(PipelineError):
                    compile_to_reg(src)


if __name__ == "__main__":
    unittest.main()
