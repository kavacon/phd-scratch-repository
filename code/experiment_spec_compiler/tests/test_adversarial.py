"""Wave 2 adversarial negative corpus tests against tampered generic ``MLIR_post``."""

from __future__ import annotations

import unittest

from experiment_spec_compiler.pipeline import compile_program
from experiment_spec_compiler.validate import certify, find_validator_binary, roundtrip_mlir


def _adversarial_cases(validator_bin) -> list[tuple[str, str, str, str]]:
    # 1. Broken independence (bogus CSE): merge two vdist.dist ops into one shared SSA value.
    src1 = "a = 0..4; b = 0..4; return a - b;"
    c1 = compile_program(src1, validator_bin=validator_bin)
    bad1 = (
        '"builtin.module"() ({\n'
        '  "func.func"() <{function_type = () -> !vdist.dist<!vdist.real>, sym_name = "main"}> ({\n'
        '    %0 = "vdist.dist"() <{law = "0..4"}> : () -> !vdist.dist<!vdist.real>\n'
        '    %1 = "vdist.sub"(%0, %0) : (!vdist.dist<!vdist.real>, !vdist.dist<!vdist.real>) -> !vdist.dist<!vdist.real>\n'
        '    "vdist.return"(%1) : (!vdist.dist<!vdist.real>) -> ()\n'
        '  }) : () -> ()\n'
        '}) : () -> ()\n'
    )

    # 2a. Dropped explicit re-preparation: remove vdist.instance on b = dist(a + 0)
    #     (making independent b share a's instance).
    src2a = "a = 0..4; b = dist(a + 0); return b - a;"
    c2a = compile_program(src2a, validator_bin=validator_bin)
    bad2a = (
        '"builtin.module"() ({\n'
        '  "func.func"() <{function_type = () -> !vdist.dist<!vdist.real>, sym_name = "main"}> ({\n'
        '    %0 = "vdist.const"() <{value = #vdist.rat<0, 1>}> : () -> !vdist.real\n'
        '    %1 = "vdist.dist"() <{law = "0..4"}> : () -> !vdist.dist<!vdist.real>\n'
        '    %2 = "vdist.add"(%1, %0) : (!vdist.dist<!vdist.real>, !vdist.real) -> !vdist.dist<!vdist.real>\n'
        '    %3 = "vdist.sub"(%2, %1) : (!vdist.dist<!vdist.real>, !vdist.dist<!vdist.real>) -> !vdist.dist<!vdist.real>\n'
        '    "vdist.return"(%3) : (!vdist.dist<!vdist.real>) -> ()\n'
        '  }) : () -> ()\n'
        '}) : () -> ()\n'
    )

    # 2b. Spurious extra independence on correlated b = a + 1
    #     (breaking uniform SAssign correlation).
    src2b = "a = 0..4; b = a + 1; return b - a;"
    c2b = compile_program(src2b, validator_bin=validator_bin)
    bad2b = (
        '"builtin.module"() ({\n'
        '  "func.func"() <{function_type = () -> !vdist.dist<!vdist.real>, sym_name = "main"}> ({\n'
        '    %0 = "vdist.const"() <{value = #vdist.rat<1, 1>}> : () -> !vdist.real\n'
        '    %1 = "vdist.dist"() <{law = "0..4"}> : () -> !vdist.dist<!vdist.real>\n'
        '    %2 = "vdist.dist"() <{law = "0..4"}> : () -> !vdist.dist<!vdist.real>\n'
        '    %3 = "vdist.add"(%2, %0) : (!vdist.dist<!vdist.real>, !vdist.real) -> !vdist.dist<!vdist.real>\n'
        '    %4 = "vdist.sub"(%3, %1) : (!vdist.dist<!vdist.real>, !vdist.dist<!vdist.real>) -> !vdist.dist<!vdist.real>\n'
        '    "vdist.return"(%4) : (!vdist.dist<!vdist.real>) -> ()\n'
        '  }) : () -> ()\n'
        '}) : () -> ()\n'
    )

    # 3. Wrong operand order: swap operands of vdist.sub and vdist.div in generic MLIR.
    src3a = "a = 0..4; b = a + 1; return b - a;"
    c3a = compile_program(src3a, validator_bin=validator_bin)
    bad3a = c3a.mlir_post.replace('"vdist.sub"(%2, %1)', '"vdist.sub"(%1, %2)')
    assert bad3a != c3a.mlir_post

    src3b = "a = 0..4; return 1 / a;"
    c3b = compile_program(src3b, validator_bin=validator_bin)
    bad3b = c3b.mlir_post.replace(
        '"vdist.div"(%0, %1) : (!vdist.real, !vdist.dist<!vdist.real>)',
        '"vdist.div"(%1, %0) : (!vdist.dist<!vdist.real>, !vdist.real)',
    )
    assert bad3b != c3b.mlir_post

    # 4. Corrupted constant: change constant 1 to 2 in generic MLIR_post.
    bad4 = c3a.mlir_post.replace("#vdist.rat<1, 1>", "#vdist.rat<2, 1>")
    assert bad4 != c3a.mlir_post

    # 5. Wrong return value: return a different live SSA value.
    bad5 = c3a.mlir_post.replace('"vdist.return"(%3)', '"vdist.return"(%1)')
    assert bad5 != c3a.mlir_post

    # 6. Wave 3 failure-erasing rewrites: 0 * (1 / a) -> 0 and (1 / a) - (1 / a) -> 0.
    src6a = "a = 0..4; return 0 * (1 / a);"
    c6a = compile_program(src6a, validator_bin=validator_bin)
    src6b = "a = 0..4; return (1 / a) - (1 / a);"
    c6b = compile_program(src6b, validator_bin=validator_bin)
    zero_real_post = (
        '"builtin.module"() ({\n'
        '  "func.func"() <{function_type = () -> !vdist.real, sym_name = "main"}> ({\n'
        '    %0 = "vdist.const"() <{value = #vdist.rat<0, 1>}> : () -> !vdist.real\n'
        '    "vdist.return"(%0) : (!vdist.real) -> ()\n'
        '  }) : () -> ()\n'
        '}) : () -> ()\n'
    )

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
    ]


class AdversarialNegativeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.validator_bin = find_validator_binary()

    def test_adversarial_generic_mlir_parses_and_is_rejected(self) -> None:
        for name, source, mlir_pre, bad_post in _adversarial_cases(self.validator_bin):
            with self.subTest(case=name):
                # Ensure tampered post-MLIR is syntactically valid generic MLIR first
                canon = roundtrip_mlir(bad_post, validator_bin=self.validator_bin)
                self.assertIn('"builtin.module"()', canon)

                res = certify(source, mlir_pre, bad_post, validator_bin=self.validator_bin)
                self.assertFalse(res.certified, f"{name} unexpectedly certified!")
                self.assertIn("REJECTED", res.message)

    def test_malformed_generic_mlir_raises_parse_error(self) -> None:
        src = "return 1;"
        c = compile_program(src, validator_bin=self.validator_bin)
        with self.assertRaises(RuntimeError):
            certify(src, c.mlir_pre, "module { bogus }", validator_bin=self.validator_bin)


if __name__ == "__main__":
    unittest.main()
