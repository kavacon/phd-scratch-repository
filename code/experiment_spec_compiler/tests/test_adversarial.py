"""Adversarial negative corpus tests against tampered generic ``MLIR_post``."""

from __future__ import annotations

import re
import unittest

from experiment_spec_compiler.pipeline import compile_program
from experiment_spec_compiler.validator import ParseError, certify
from tests.fixtures import assert_mlir_roundtrips


def _replace_return_with_earlier_ssa(mlir_text: str) -> str:
    """Replace the returned SSA value with an earlier live SSA value of the same type."""
    ret_match = re.search(
        r'"vdist\.return"\((%[^)]+)\) : \(([^)]+)\) -> \(\)',
        mlir_text,
    )
    assert ret_match is not None, f"Could not find vdist.return in:\n{mlir_text}"
    ret_ssa, ret_type = ret_match.group(1), ret_match.group(2)

    candidates = [
        m.group(1)
        for m in re.finditer(
            r'(%[^\s=]+) = "[^"]+"\([^)]*\)(?: <\{[^}]*\}>)? : \([^)]*\) -> '
            + re.escape(ret_type),
            mlir_text,
        )
        if m.group(1) != ret_ssa
    ]
    assert candidates, f"No earlier SSA value of type {ret_type} in:\n{mlir_text}"
    return (
        mlir_text[: ret_match.start(1)]
        + candidates[0]
        + mlir_text[ret_match.end(1) :]
    )


def _adversarial_cases() -> list[tuple[str, str, str, str]]:
    # 1. Broken independence (bogus CSE): merge two vdist.dist ops into one shared SSA value.
    src1 = "a = 0..4; b = 0..4; return a - b;"
    c1 = compile_program(src1)
    bad1 = compile_program("a = 0..4; b = a; return a - b;").mlir_post

    # 2a. Dropped explicit re-preparation: remove vdist.instance on b = <a + 0>
    #     (making independent b share a's instance).
    src2a = "a = 0..4; b = <a + 0>; return b - a;"
    c2a = compile_program(src2a)
    bad2a = compile_program("a = 0..4; b = a + 0; return b - a;").mlir_post

    # 2b. Spurious extra independence on correlated b = a + 1
    #     (breaking uniform SAssign correlation).
    src2b = "a = 0..4; b = a + 1; return b - a;"
    c2b = compile_program(src2b)
    bad2b = compile_program("a = 0..4; b = <a + 1>; return b - a;").mlir_post

    # 3. Wrong operand order: swap operands of vdist.sub and vdist.div in generic MLIR.
    src3a = "a = 0..4; b = a + 1; return b - a;"
    c3a = compile_program(src3a)
    bad3a = compile_program("a = 0..4; b = a + 1; return a - b;").mlir_post

    src3b = "a = 0..4; return 1 / a;"
    c3b = compile_program(src3b)
    bad3b = compile_program("a = 0..4; return a / 1;").mlir_post

    # 4. Corrupted constant: change constant 1 to 2 in generic MLIR_post.
    bad4 = compile_program("a = 0..4; b = a + 2; return b - a;").mlir_post

    # 5. Wrong return value: return a different live SSA value.
    bad5 = _replace_return_with_earlier_ssa(c3a.mlir_post)

    # 6. Failure-erasing rewrites: 0 * (1 / a) -> 0 and (1 / a) - (1 / a) -> 0.
    src6a = "a = 0..4; return 0 * (1 / a);"
    c6a = compile_program(src6a)
    src6b = "a = 0..4; return (1 / a) - (1 / a);"
    c6b = compile_program(src6b)
    zero_real_post = compile_program("return 0;").mlir_post

    # 7. Stage 4 adversarial cases: wrong non-commutative op under commutativity,
    #    correlated same-law leaf mismatch, dropped independence across x * 1,
    #    and failure-erasing mul combine to bare zero.
    src7a = "a = 0..4; b = 0..8; return (a + b) + (b - a);"
    c7a = compile_program(src7a)
    bad7a = compile_program("a = 0..4; b = 0..8; return (a + b) + (a - b);").mlir_post

    src7b = "a = 0..4; b = <a * 1>; return b - a;"
    c7b = compile_program(src7b)
    bad7b = compile_program("a = 0..4; b = a * 1; return b - a;").mlir_post

    src7c = "a = 0..4; return ((1 / a) * 2) * 0;"
    c7c = compile_program(src7c)

    src7d = "a = 0..4; b = 0..4; return (a + 1) + (b - a);"
    c7d = compile_program(src7d)
    bad7d = compile_program("a = 0..4; b = 0..4; return (a + 1) + (a - b);").mlir_post

    return [
        ("1_broken_independence_bogus_cse", src1, c1.mlir_pre, bad1),
        ("2a_dropped_indep_add_zero", src2a, c2a.mlir_pre, bad2a),
        ("2b_spurious_indep_on_correlated_assign", src2b, c2b.mlir_pre, bad2b),
        ("3a_swapped_sub_operands", src3a, c3a.mlir_pre, bad3a),
        ("3b_swapped_div_operands", src3b, c3b.mlir_pre, bad3b),
        ("4_corrupted_constant_1_to_2", src3a, c3a.mlir_pre, bad4),
        ("5_wrong_return_ssa", src3a, c3a.mlir_pre, bad5),
        ("6a_failure_erasing_zero_mul_inv", src6a, c6a.mlir_pre, zero_real_post),
        ("6b_failure_erasing_inv_sub_inv", src6b, c6b.mlir_pre, zero_real_post),
        ("7a_commutative_correlation_swap", src7a, c7a.mlir_pre, bad7a),
        ("7b_dropped_indep_mul_one", src7b, c7b.mlir_pre, bad7b),
        ("7c_failure_erasing_mul_combine_zero", src7c, c7c.mlir_pre, zero_real_post),
        ("7d_commutative_same_law_leaf_mismatch", src7d, c7d.mlir_pre, bad7d),
    ]


class AdversarialNegativeTest(unittest.TestCase):
    def test_adversarial_generic_mlir_parses_and_is_rejected(self) -> None:
        for name, source, mlir_pre, bad_post in _adversarial_cases():
            with self.subTest(case=name):
                canon = assert_mlir_roundtrips(self, bad_post)
                self.assertIn('"builtin.module"()', canon)

                res = certify(source, mlir_pre, bad_post)
                self.assertFalse(res.certified, f"{name} unexpectedly certified!")
                self.assertIn("REJECTED", res.message)

    def test_malformed_generic_mlir_raises_parse_error(self) -> None:
        src = "return 1;"
        c = compile_program(src)
        with self.assertRaises(ParseError):
            certify(src, c.mlir_pre, "module { bogus }")


if __name__ == "__main__":
    unittest.main()
