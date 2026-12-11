"""Wave 2 adversarial negative corpus tests against mutated ``MLIR_post``."""

from __future__ import annotations

import unittest

from experiment_spec_compiler.elaborate import Prog
from experiment_spec_compiler.pipeline import compile_program
from experiment_spec_compiler.validate import certify, find_validator_binary, to_sexpr


def _adversarial_cases() -> list[tuple[str, Prog, str, str]]:
    # 1. Broken independence (bogus CSE): merge two vdist.dist ops into one shared SSA value.
    c1 = compile_program("a = dist(u); b = dist(u); return a - b;")
    bad1 = (
        "module {\n"
        "  func.func @main() -> !vdist.dist<!vdist.real> {\n"
        '    %0 = vdist.dist "u" : !vdist.dist<!vdist.real>\n'
        "    %1 = vdist.sub %0, %0 : !vdist.dist<!vdist.real>, !vdist.dist<!vdist.real> -> !vdist.dist<!vdist.real>\n"
        "    vdist.return %1 : !vdist.dist<!vdist.real>\n"
        "  }\n"
        "}\n"
    )

    # 2a. Dropped explicit re-preparation: remove vdist.instance on b = dist(a + 0)
    #     (making independent b share a's instance).
    c2a = compile_program("a = dist(u); b = dist(a + 0); return b - a;")
    bad2a = (
        "module {\n"
        "  func.func @main() -> !vdist.dist<!vdist.real> {\n"
        "    %0 = vdist.const #vdist.rat<0, 1> : !vdist.real\n"
        '    %1 = vdist.dist "u" : !vdist.dist<!vdist.real>\n'
        "    %2 = vdist.add %1, %0 : !vdist.dist<!vdist.real>, !vdist.real -> !vdist.dist<!vdist.real>\n"
        "    %3 = vdist.sub %2, %1 : !vdist.dist<!vdist.real>, !vdist.dist<!vdist.real> -> !vdist.dist<!vdist.real>\n"
        "    vdist.return %3 : !vdist.dist<!vdist.real>\n"
        "  }\n"
        "}\n"
    )

    # 2b. Spurious extra independence on correlated b = a + 1
    #     (breaking uniform SAssign correlation).
    c2b = compile_program("a = dist(u); b = a + 1; return b - a;")
    bad2b = (
        "module {\n"
        "  func.func @main() -> !vdist.dist<!vdist.real> {\n"
        "    %0 = vdist.const #vdist.rat<1, 1> : !vdist.real\n"
        '    %1 = vdist.dist "u" : !vdist.dist<!vdist.real>\n'
        '    %2 = vdist.dist "u" : !vdist.dist<!vdist.real>\n'
        "    %3 = vdist.add %2, %0 : !vdist.dist<!vdist.real>, !vdist.real -> !vdist.dist<!vdist.real>\n"
        "    %4 = vdist.sub %3, %1 : !vdist.dist<!vdist.real>, !vdist.dist<!vdist.real> -> !vdist.dist<!vdist.real>\n"
        "    vdist.return %4 : !vdist.dist<!vdist.real>\n"
        "  }\n"
        "}\n"
    )

    # 3. Wrong operand order: swap operands of vdist.sub and vdist.div.
    c3a = compile_program("a = dist(u); b = a + 1; return b - a;")
    bad3a = c3a.mlir_post.replace("vdist.sub %2, %1", "vdist.sub %1, %2")
    assert bad3a != c3a.mlir_post

    c3b = compile_program("a = dist(u); return 1 / a;")
    bad3b = c3b.mlir_post.replace(
        "vdist.div %0, %1 : !vdist.real, !vdist.dist<!vdist.real>",
        "vdist.div %1, %0 : !vdist.dist<!vdist.real>, !vdist.real",
    )
    assert bad3b != c3b.mlir_post

    # 4. Corrupted constant: change constant 1 to 2 in MLIR_post.
    bad4 = c3a.mlir_post.replace("#vdist.rat<1, 1>", "#vdist.rat<2, 1>")
    assert bad4 != c3a.mlir_post

    # 5. Wrong return value: return a different live SSA value.
    bad5 = c3a.mlir_post.replace("vdist.return %3", "vdist.return %1")
    assert bad5 != c3a.mlir_post

    # 6. Wave 3 failure-erasing rewrites: 0 * (1 / a) -> 0 and (1 / a) - (1 / a) -> 0.
    c6a = compile_program("a = dist(u); return 0 * (1 / a);")
    c6b = compile_program("a = dist(u); return (1 / a) - (1 / a);")
    zero_real_post = (
        "module {\n"
        "  func.func @main() -> !vdist.real {\n"
        "    %0 = vdist.const #vdist.rat<0, 1> : !vdist.real\n"
        "    vdist.return %0 : !vdist.real\n"
        "  }\n"
        "}\n"
    )

    return [
        ("1_broken_independence_bogus_cse", c1.elaboration.prog, c1.mlir_pre, bad1),
        ("2a_dropped_indep_add_zero", c2a.elaboration.prog, c2a.mlir_pre, bad2a),
        ("2b_spurious_indep_on_correlated_assign", c2b.elaboration.prog, c2b.mlir_pre, bad2b),
        ("3a_swapped_sub_operands", c3a.elaboration.prog, c3a.mlir_pre, bad3a),
        ("3b_swapped_div_operands", c3b.elaboration.prog, c3b.mlir_pre, bad3b),
        ("4_corrupted_constant_1_to_2", c3a.elaboration.prog, c3a.mlir_pre, bad4),
        ("5_wrong_return_ssa", c3a.elaboration.prog, c3a.mlir_pre, bad5),
        ("6a_failure_erasing_zero_mul_inv", c6a.elaboration.prog, c6a.mlir_pre, zero_real_post),
        ("6b_failure_erasing_inv_sub_inv", c6b.elaboration.prog, c6b.mlir_pre, zero_real_post),
    ]


class AdversarialNegativeTest(unittest.TestCase):
    def test_adversarial_sexpr_serialises_cleanly(self) -> None:
        for name, prog, mlir_pre, bad_post in _adversarial_cases():
            with self.subTest(case=name):
                sexpr = to_sexpr(prog, mlir_pre, bad_post)
                self.assertTrue(sexpr.startswith("(certify (prog "))

    def test_adversarial_rejected_by_validator(self) -> None:
        try:
            validator_bin = find_validator_binary()
        except FileNotFoundError as exc:
            self.skipTest(f"spec-validator binary unavailable (awaiting Gate 2): {exc}")

        for name, prog, mlir_pre, bad_post in _adversarial_cases():
            with self.subTest(case=name):
                res = certify(prog, mlir_pre, bad_post, validator_bin=validator_bin)
                self.assertFalse(res.certified, f"{name} unexpectedly certified!")
                self.assertIn("REJECTED", res.message)


if __name__ == "__main__":
    unittest.main()
