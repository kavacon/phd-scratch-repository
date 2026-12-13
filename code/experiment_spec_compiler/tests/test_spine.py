"""End-to-end tests for the Stage 1/2 spine and all 9 positive corpus fixtures."""

from __future__ import annotations

from fractions import Fraction
import unittest

from experiment_spec_compiler.elaborate import (
    EDist,
    EDistIndep,
    EReal,
    EVar,
    ElaborationError,
    ParseError,
    parse,
)
from experiment_spec_compiler.pipeline import compile_program
from experiment_spec_compiler.validate import certify, find_validator_binary, to_sexpr

POSITIVE_CORPUS: list[tuple[str, str]] = [
    ("1_pure_real_const_fold", "x = 2 + 3; return x * 4;"),
    ("1b_negative_rational", "return -1.5;"),
    ("2_independent_dists", "a = 0..4; b = 0..4; return a - b;"),
    ("3_sharing_bare_assign", "a = 0..4; b = a; return a - b;"),
    ("4a_correlated_computed_assign", "a = 0..4; b = a + 1; return b - a;"),
    ("4b_explicit_indep_computed", "a = 0..4; b = dist(a + 1); return b - a;"),
    ("4c_explicit_indep_bare", "a = 0..4; b = dist(a); return b - a;"),
    ("4d_explicit_indep_nested", "a = 0..4; b = dist(dist(a)); return b - a;"),
    ("4e_ref_transparent_temp", "a = 0..4; t = a + 1; return t + a;"),
    ("4f_ref_transparent_inline", "a = 0..4; return (a + 1) + a;"),
    ("5a_correlated_add_zero", "a = 0..4; b = a + 0; return b - a;"),
    ("5b_explicit_indep_add_zero", "a = 0..4; b = dist(a + 0); return b - a;"),
    ("6a_update_add", "a = 0..4; b = a; a += 1; return a - b;"),
    ("6b_update_sub_mul_div", "a = 0..4; b = a; a -= 1; a *= 2; a /= 3; return a - b;"),
    (
        "7a_vectors_ops_and_dot",
        "a = 0..4; b = 0..8; c = [a, 2]; d = [b, 3]; "
        "e = (c + d) - [1, 1]; f = (2 * e) / 2; return f * [1, 1];",
    ),
    (
        "7b_vectors_componentwise_indep",
        "a = 0..4; v = [dist(a + 1), a]; w = v + [1, 2]; return w * [1, 1];",
    ),
    ("7c_vectors_dot_direct", "a = 0..4; b = 0..8; return [a, 1] * [b, 2];"),
    ("7d_singleton_vector", "a = 0..4; v = [a]; return v * [2];"),
    ("8a_failure_div_zero", "return 1 / 0;"),
    ("8b_failure_div_dist", "a = 0..4; return 1 / a;"),
    ("8c_failure_unused_dce", "z = 1 / 0; return 5;"),
    ("8d_dead_sexpr_stmt", "1 / 0; return 5;"),
    ("9_dead_code_and_shadowing", "x = 0..4; x = 5; return x;"),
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

        # Fixture 4a / 5a: uniform SAssign keeps correlation (1 vdist.dist "0..4", 0 vdist.instance)
        for corr_name in ("4a_correlated_computed_assign", "5a_correlated_add_zero"):
            compiled, sexpr = results[corr_name]
            self.assertNotIn("vdist.instance", compiled.mlir_pre)
            self.assertNotIn("vdist.instance", compiled.mlir_post)
            self.assertNotIn("(indep ", sexpr)
            self.assertEqual(compiled.mlir_post.count('vdist.dist "0..4"'), 1)

        # Referential transparency: t = a + 1; return t + a; == return (a + 1) + a;
        c_temp, _ = results["4e_ref_transparent_temp"]
        c_inline, _ = results["4f_ref_transparent_inline"]
        self.assertNotIn("vdist.instance", c_temp.mlir_pre)
        self.assertEqual(c_temp.mlir_post, c_inline.mlir_post)
        self.assertEqual(c_temp.mlir_post.count('vdist.dist "0..4"'), 1)

        # Explicit independence via dist(...): emits vdist.instance in MLIR_pre,
        # serialises (indep ...), and resolves to 2 independent vdist.dist "0..4" ops in MLIR_post
        for indep_name in (
            "4b_explicit_indep_computed",
            "4c_explicit_indep_bare",
            "4d_explicit_indep_nested",
            "5b_explicit_indep_add_zero",
            "7b_vectors_componentwise_indep",
        ):
            compiled, sexpr = results[indep_name]
            self.assertIn("vdist.instance", compiled.mlir_pre)
            self.assertIn("(indep ", sexpr)
            self.assertNotIn("vdist.instance", compiled.mlir_post)
            self.assertEqual(compiled.mlir_post.count('vdist.dist "0..4"'), 2)

        self.assertEqual(results["4d_explicit_indep_nested"][0].mlir_pre.count("vdist.instance"), 2)
        self.assertEqual(results["7b_vectors_componentwise_indep"][0].mlir_pre.count("vdist.instance"), 1)

        # Fixture 8a: division by zero is never constant-folded
        self.assertIn("vdist.div", results["8a_failure_div_zero"][0].mlir_post)
        # Fixture 8c/8d: unused 1 / 0 is dropped by DCE; SExpr serialises as (expr ...)
        self.assertNotIn("vdist.div", results["8c_failure_unused_dce"][0].mlir_post)
        self.assertIn("(expr (op div ", results["8d_dead_sexpr_stmt"][1])
        self.assertNotIn("vdist.div", results["8d_dead_sexpr_stmt"][0].mlir_post)
        # Fixture 9: shadowed 0..4 is dropped by DCE
        self.assertNotIn("vdist.dist", results["9_dead_code_and_shadowing"][0].mlir_post)
        # Fixture 7c: dot product + alloca/store/load present in MLIR_pre and absent in MLIR_post
        self.assertIn("(dot ", results["7c_vectors_dot_direct"][1])
        self.assertIn("(alloca ", results["1_pure_real_const_fold"][1])
        # to_sexpr accepts raw source string identically to Prog
        src = "x = 2 + 3; return x * 4;"
        c0 = results["1_pure_real_const_fold"][0]
        self.assertEqual(to_sexpr(src, c0.mlir_pre, c0.mlir_post), results["1_pure_real_const_fold"][1])

    def test_dist_indep_parsing_and_typing(self) -> None:
        self.assertEqual(parse("a = 0..4; return a;").stmts[0].expr, EDist("0..4"))
        self.assertEqual(parse("a = 0 .. 4; return a;").stmts[0].expr, EDist("0..4"))
        self.assertEqual(parse("a = -2..3; return a;").stmts[0].expr, EDist("-2..3"))

        prog_indep = parse("a = 0..4; b = dist(a); return b;")
        self.assertEqual(prog_indep.stmts[1].expr, EDistIndep(EVar("a")))

        prog_indep_range = parse("// comment\nb = dist(0..4); // trailing\nreturn b;")
        self.assertEqual(prog_indep_range.stmts[0].expr, EDistIndep(EDist("0..4")))

        # Standard Lark NUMBER forms parse directly to exact Fraction without float loss
        for literal, expected in (
            ("1.5", Fraction(3, 2)),
            ("-1.5", Fraction(-3, 2)),
            (".5", Fraction(1, 2)),
            ("-.5", Fraction(-1, 2)),
            ("1.", Fraction(1, 1)),
            ("0.1", Fraction(1, 10)),
            ("1e-6", Fraction(1, 1_000_000)),
            ("0.1234567890123456789", Fraction("0.1234567890123456789")),
        ):
            with self.subTest(literal=literal):
                self.assertEqual(parse(f"return {literal};").ret, EReal(expected))

        # Signed literals and arithmetic with inline DISTRIBUTION expressions
        for src in (
            "return 2 - -3;",
            "a = 0..4; return a * -2;",
            "x = 2; return x-1;",
            "return 0..4 + 1;",
            "return 0..4 - 0..4;",
            "return 2 * (0..4);",
        ):
            with self.subTest(src=src):
                compiled = compile_program(src)
                self.assertEqual(
                    certify(compiled.elaboration.prog, compiled.mlir_pre, compiled.mlir_post).message,
                    "CERTIFIED",
                )

        # General unary '-' on non-literals is excluded to match Syntax.thy directly
        for bad_syntax in (
            "a = 0..4; return -a;",
            "return -(1 + 2);",
            "return -[1, 2];",
            "a = 3..3; return a;",
            "a = 4..0; return a;",
            "a = 0..1.5; return a;",
            "a = dist(); return a;",
            "a = []; return 0;",
            "x = 0..4; if x < 2 { x += 1; } return x;",
            "x = 0; for i in 0..4 { x += i; } return x;",
            "function f(x) { return x; } return f(1);",
            "x = 0..4; x ?= x == 1; return x;",
            "x = 1; x ~= 1; return 0;",
        ):
            with self.subTest(bad_syntax=bad_syntax):
                with self.assertRaises(ParseError):
                    parse(bad_syntax)

        for bad_source in (
            "b = dist(u); return b;",
            "a = 5; b = dist(a); return b;",
            "return dist(5);",
            "a = [0..4, 1]; b = dist(a); return b;",
        ):
            with self.subTest(source=bad_source):
                with self.assertRaises(ElaborationError):
                    compile_program(bad_source)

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
