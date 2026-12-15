"""Stage 3 algebraic rewrite and failure-erasing negative tests."""

from __future__ import annotations

import unittest

from experiment_spec_compiler.pipeline import compile_program
from experiment_spec_compiler.validator import certify
from tests.fixtures import POSITIVE_CORPUS, assert_mlir_roundtrips


_REWRITE_PROGRAMS: list[tuple[str, str]] = [
    ("add_const_assoc", "a = 0..4; return (a + 1) + 2;"),
    ("add_sub_cancel", "a = 0..4; return (a + 1) - 1;"),
    ("sub_const_assoc", "a = 0..4; return (a - 1) - 2;"),
    ("const_plus_sub", "a = 0..4; return 2 + (a - 1);"),
    ("rational_const_combine", "a = 0..4; return (a + 0.5) + 0.25;"),
    ("div_plus_zero", "a = 0..4; return (1 / a) + 0;"),
    ("div_zero_plus_zero", "return (1 / 0) + 0;"),
    ("correlated_add_zero", "a = 0..4; b = a + 0; return b - a;"),
    ("explicit_indep_identity", "a = 0..4; b = <a + 0>; return b - a;"),
]


class Stage3RewriteTest(unittest.TestCase):
    def _compile_and_certify(self, source: str, *, rewrites: bool, record_stages: bool = False):
        compiled = compile_program(
            source,
            rewrites=rewrites,
            record_stages=record_stages,
        )
        res = certify(
            source,
            compiled.mlir_pre,
            compiled.mlir_post,
        )
        return compiled, res

    def test_positive_corpus_certifies_with_rewrites_on(self) -> None:
        for name, source in POSITIVE_CORPUS:
            with self.subTest(fixture=name):
                compiled, res = self._compile_and_certify(source, rewrites=True)
                self.assertTrue(res.certified, f"{name} (rewrites=True) rejected: {res.message}")
                self.assertEqual(res.message, "CERTIFIED")
                assert_mlir_roundtrips(self, compiled.mlir_post)

    def test_rewrite_programs_certify_off_and_on(self) -> None:
        for name, source in _REWRITE_PROGRAMS:
            for rewrites in (False, True):
                with self.subTest(program=name, rewrites=rewrites):
                    compiled, res = self._compile_and_certify(source, rewrites=rewrites)
                    self.assertTrue(res.certified, f"{name} (rewrites={rewrites}) rejected: {res.message}")
                    self.assertEqual(res.message, "CERTIFIED")
                    assert_mlir_roundtrips(self, compiled.mlir_post)

    def test_proven_rewrite_shapes(self) -> None:
        # (a + 1) + 2 -> a + 3
        c_assoc, res_assoc = self._compile_and_certify(
            "a = 0..4; return (a + 1) + 2;", rewrites=True
        )
        self.assertTrue(res_assoc.certified, res_assoc.message)
        self.assertIn("#vdist.rat<3, 1>", c_assoc.mlir_post)
        self.assertNotIn("#vdist.rat<1, 1>", c_assoc.mlir_post)
        self.assertNotIn("#vdist.rat<2, 1>", c_assoc.mlir_post)
        self.assertEqual(c_assoc.mlir_post.count('"vdist.add"'), 1)

        # (a + 1) - 1 -> a
        c_cancel, res_cancel = self._compile_and_certify(
            "a = 0..4; return (a + 1) - 1;", rewrites=True
        )
        self.assertTrue(res_cancel.certified, res_cancel.message)
        self.assertNotIn('"vdist.add"', c_cancel.mlir_post)
        self.assertNotIn('"vdist.sub"', c_cancel.mlir_post)
        self.assertNotIn('"vdist.const"', c_cancel.mlir_post)
        self.assertEqual(c_cancel.mlir_post.count('law = "0..4"'), 1)

        # (a - 1) - 2 -> a - 3
        c_sub_assoc, res_sub_assoc = self._compile_and_certify(
            "a = 0..4; return (a - 1) - 2;", rewrites=True
        )
        self.assertTrue(res_sub_assoc.certified, res_sub_assoc.message)
        self.assertIn("#vdist.rat<3, 1>", c_sub_assoc.mlir_post)
        self.assertEqual(c_sub_assoc.mlir_post.count('"vdist.sub"'), 1)

        # 2 + (a - 1) -> a + 1
        c_comm, res_comm = self._compile_and_certify(
            "a = 0..4; return 2 + (a - 1);", rewrites=True
        )
        self.assertTrue(res_comm.certified, res_comm.message)
        self.assertIn("#vdist.rat<1, 1>", c_comm.mlir_post)
        self.assertIn('"vdist.add"', c_comm.mlir_post)
        self.assertNotIn('"vdist.sub"', c_comm.mlir_post)

        # (a + 0.5) + 0.25 -> a + 3/4
        c_rat, res_rat = self._compile_and_certify(
            "a = 0..4; return (a + 0.5) + 0.25;", rewrites=True
        )
        self.assertTrue(res_rat.certified, res_rat.message)
        self.assertIn("#vdist.rat<3, 4>", c_rat.mlir_post)
        self.assertEqual(c_rat.mlir_post.count('"vdist.add"'), 1)

        # (1 / a) + 0 -> 1 / a
        c_div_id, res_div_id = self._compile_and_certify(
            "a = 0..4; return (1 / a) + 0;", rewrites=True
        )
        self.assertTrue(res_div_id.certified, res_div_id.message)
        self.assertNotIn('"vdist.add"', c_div_id.mlir_post)
        self.assertIn('"vdist.div"', c_div_id.mlir_post)

        # (1 / 0) + 0 -> 1 / 0 (retains division by zero)
        c_div_zero, res_div_zero = self._compile_and_certify(
            "return (1 / 0) + 0;", rewrites=True
        )
        self.assertTrue(res_div_zero.certified, res_div_zero.message)
        self.assertNotIn('"vdist.add"', c_div_zero.mlir_post)
        self.assertIn('"vdist.div"', c_div_zero.mlir_post)

    def test_explicit_indep_identity_preserves_independence_with_rewrites(self) -> None:
        c_indep, res_indep = self._compile_and_certify(
            "a = 0..4; b = <a + 0>; return b - a;",
            rewrites=True,
            record_stages=True,
        )
        self.assertTrue(res_indep.certified, res_indep.message)
        self.assertEqual(res_indep.message, "CERTIFIED")
        self.assertIn('"vdist.instance"', c_indep.mlir_pre)

        stages = dict(c_indep.stages)
        self.assertIn("vdist-rewrites", stages)
        self.assertIn('"vdist.instance"', stages["vdist-rewrites"])

        self.assertNotIn('"vdist.instance"', c_indep.mlir_post)
        self.assertNotIn('"vdist.add"', c_indep.mlir_post)
        self.assertEqual(c_indep.mlir_post.count('law = "0..4"'), 2)

        c_corr, res_corr = self._compile_and_certify(
            "a = 0..4; b = a + 0; return b - a;",
            rewrites=True,
        )
        self.assertTrue(res_corr.certified, res_corr.message)
        self.assertEqual(res_corr.message, "CERTIFIED")
        self.assertNotIn('"vdist.instance"', c_corr.mlir_pre)
        self.assertNotIn('"vdist.instance"', c_corr.mlir_post)
        self.assertNotIn('"vdist.add"', c_corr.mlir_post)
        self.assertEqual(c_corr.mlir_post.count('law = "0..4"'), 1)

    def test_failure_erasing_rewrites_not_applied_and_rejected(self) -> None:
        # Both programs must keep failure-sensitive ops under rewrites=True and certify.
        src_mul = "a = 0..4; return 0 * (1 / a);"
        c_mul, res_mul = self._compile_and_certify(src_mul, rewrites=True)
        self.assertTrue(res_mul.certified, res_mul.message)
        self.assertIn('"vdist.mul"', c_mul.mlir_post)
        self.assertIn('"vdist.div"', c_mul.mlir_post)

        src_sub = "a = 0..4; return (1 / a) - (1 / a);"
        c_sub, res_sub = self._compile_and_certify(src_sub, rewrites=True)
        self.assertTrue(res_sub.certified, res_sub.message)
        self.assertIn('"vdist.sub"', c_sub.mlir_post)
        self.assertIn('"vdist.div"', c_sub.mlir_post)

        zero_real_post = compile_program("return 0;").mlir_post
        zero_mul_a_post = compile_program("a = 0..4; return 0 * a;").mlir_post

        negative_cases = [
            ("0_mul_inv_a_to_0_real", src_mul, c_mul.mlir_pre, zero_real_post),
            ("0_mul_inv_a_to_0_mul_a", src_mul, c_mul.mlir_pre, zero_mul_a_post),
            ("inv_a_sub_inv_a_to_0_real", src_sub, c_sub.mlir_pre, zero_real_post),
        ]

        for name, source, mlir_pre, bad_post in negative_cases:
            with self.subTest(case=name):
                res = certify(source, mlir_pre, bad_post)
                self.assertFalse(res.certified, f"{name} unexpectedly certified!")
                self.assertIn("REJECTED", res.message)


if __name__ == "__main__":
    unittest.main()
