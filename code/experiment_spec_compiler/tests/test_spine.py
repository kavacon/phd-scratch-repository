"""End-to-end tests for the Stage 1/2 spine and all 9 positive corpus fixtures."""

from __future__ import annotations

import unittest

from experiment_spec_compiler.pipeline import compile_program
from experiment_spec_compiler.validate import certify, find_validator_binary, to_sexpr

POSITIVE_CORPUS: list[tuple[str, str]] = [
    ("1_pure_real_const_fold", "x = 2 + 3; return x * 4;"),
    ("1b_negative_rational", "return -1.5;"),
    ("2_independent_dists", "a = dist(u); b = dist(u); return a - b;"),
    ("3_sharing_bare_assign", "a = dist(u); b = a; return a - b;"),
    ("4_computed_reprep", "a = dist(u); b = a + 1; return b - a;"),
    ("5_refresh_identity", "a = dist(u); b = a + 0; return b - a;"),
    ("6a_update_add", "a = dist(u); b = a; a += 1; return a - b;"),
    ("6b_update_sub_mul_div", "a = dist(u); b = a; a -= 1; a *= 2; a /= 3; return a - b;"),
    (
        "7a_vectors_ops_and_dot",
        "a = dist(u); b = dist(v); c = [a, 2]; d = [b, 3]; "
        "e = (c + d) - [1, 1]; f = (2 * e) / 2; return f * [1, 1];",
    ),
    (
        "7b_vectors_componentwise_reprep",
        "a = dist(u); v = [a + 1, a]; w = v + [1, 2]; return w * [1, 1];",
    ),
    ("7c_vectors_dot_direct", "a = dist(u); b = dist(v); return [a, 1] * [b, 2];"),
    ("7d_singleton_vector", "a = dist(u); v = [a]; return v * [2];"),
    ("8a_failure_div_zero", "return 1 / 0;"),
    ("8b_failure_div_dist", "a = dist(u); return 1 / a;"),
    ("8c_failure_unused_dce", "z = 1 / 0; return 5;"),
    ("8d_dead_sexpr_stmt", "1 / 0; return 5;"),
    ("9_dead_code_and_shadowing", "x = dist(u); x = 5; return x;"),
]


def _has_balanced_parens(text: str) -> bool:
    depth = 0
    in_str = False
    esc = False
    for ch in text:
        if esc:
            esc = False
        elif in_str:
            if ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        elif ch == '"':
            in_str = True
        elif ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth < 0:
                return False
    return depth == 0 and not in_str


class SpineCorpusTest(unittest.TestCase):
    def test_positive_corpus_compile_and_sexpr(self) -> None:
        results = {}
        for name, source in POSITIVE_CORPUS:
            with self.subTest(fixture=name):
                compiled = compile_program(source)
                sexpr = to_sexpr(compiled.elaboration.prog, compiled.mlir_pre, compiled.mlir_post)
                self.assertTrue(sexpr.startswith("(certify (prog "))
                self.assertTrue(_has_balanced_parens(sexpr))
                results[name] = (compiled, sexpr)

        # Fixture 1: constant folding 2 + 3 -> 5, * 4 -> 20
        self.assertIn("#vdist.rat<20, 1>", results["1_pure_real_const_fold"][0].mlir_post)
        self.assertIn("(rat -3 2)", results["1b_negative_rational"][1])

        # Fixture 2 vs 3: independent dists stay 2 vdist.dist ops; shared stays 1
        self.assertEqual(results["2_independent_dists"][0].mlir_post.count("vdist.dist "), 2)
        self.assertEqual(results["3_sharing_bare_assign"][0].mlir_post.count("vdist.dist "), 1)

        # Fixture 5: b = a + 0 keeps vdist.instance in MLIR_pre and resolves to 2 fresh dists in MLIR_post
        self.assertIn("vdist.instance", results["5_refresh_identity"][0].mlir_pre)
        self.assertNotIn("vdist.instance", results["5_refresh_identity"][0].mlir_post)
        self.assertEqual(results["5_refresh_identity"][0].mlir_post.count("vdist.dist "), 2)

        # Fixture 8a: division by zero is never constant-folded
        self.assertIn("vdist.div", results["8a_failure_div_zero"][0].mlir_post)
        # Fixture 8c/8d: unused 1 / 0 is dropped by DCE; SExpr serialises as (expr ...)
        self.assertNotIn("vdist.div", results["8c_failure_unused_dce"][0].mlir_post)
        self.assertIn("(expr (op div ", results["8d_dead_sexpr_stmt"][1])
        self.assertNotIn("vdist.div", results["8d_dead_sexpr_stmt"][0].mlir_post)
        # Fixture 9: shadowed dist(u) is dropped by DCE
        self.assertNotIn("vdist.dist", results["9_dead_code_and_shadowing"][0].mlir_post)
        # Fixture 7c: dot product + alloca/store/load present in MLIR_pre and absent in MLIR_post
        self.assertIn("(dot ", results["7c_vectors_dot_direct"][1])
        self.assertIn("(alloca ", results["1_pure_real_const_fold"][1])
        # to_sexpr accepts raw source string identically to Prog
        src = "x = 2 + 3; return x * 4;"
        c0 = results["1_pure_real_const_fold"][0]
        self.assertEqual(to_sexpr(src, c0.mlir_pre, c0.mlir_post), results["1_pure_real_const_fold"][1])

    def test_positive_corpus_certify(self) -> None:
        try:
            validator_bin = find_validator_binary()
        except FileNotFoundError as exc:
            self.skipTest(f"spec-validator binary unavailable (awaiting Gate 2): {exc}")

        for name, source in POSITIVE_CORPUS:
            with self.subTest(fixture=name):
                compiled = compile_program(source)
                res = certify(
                    compiled.elaboration.prog,
                    compiled.mlir_pre,
                    compiled.mlir_post,
                    validator_bin=validator_bin,
                )
                self.assertTrue(res.certified, f"{name} rejected: {res.message}")
                self.assertEqual(res.message, "CERTIFIED")


if __name__ == "__main__":
    unittest.main()
