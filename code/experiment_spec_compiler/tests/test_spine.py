"""End-to-end tests for the Stage 1/2 spine, generic MLIR codec, CLI, and positive corpus."""

from __future__ import annotations

import io
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
import subprocess
import tempfile
import unittest

from experiment_spec_compiler.cli import main as cli_main
from experiment_spec_compiler.pipeline import PipelineError, compile_program
from experiment_spec_compiler.validator import (
    ElaborationError,
    ParseError,
    certify,
    elaborate,
    find_validator_binary,
    roundtrip_src,
)
from tests.fixtures import POSITIVE_CORPUS, assert_mlir_roundtrips


class SpineCorpusTest(unittest.TestCase):
    def test_positive_corpus_compile_certify_and_roundtrip(self) -> None:
        results = {}
        for name, source in POSITIVE_CORPUS:
            with self.subTest(fixture=name):
                canon_src = roundtrip_src(source)
                self.assertEqual(roundtrip_src(canon_src), canon_src)

                compiled = compile_program(source)
                self.assertIn('"builtin.module"()', compiled.mlir_pre)
                self.assertIn('"func.func"()', compiled.mlir_pre)
                self.assertIn('"vdist.return"(', compiled.mlir_pre)
                self.assertIn('"builtin.module"()', compiled.mlir_post)
                self.assertIn('"func.func"()', compiled.mlir_post)
                self.assertIn('"vdist.return"(', compiled.mlir_post)

                assert_mlir_roundtrips(self, compiled.mlir_pre)
                assert_mlir_roundtrips(self, compiled.mlir_post)

                res = certify(source, compiled.mlir_pre, compiled.mlir_post)
                self.assertTrue(res.certified, f"{name} rejected: {res.message}")
                self.assertEqual(res.message, "CERTIFIED")
                results[name] = compiled

        # Fixture 1: constant folding 2 + 3 -> 5, * 4 -> 20; alloca promoted out
        self.assertIn('"memref.alloca"()', results["1_pure_real_const_fold"].mlir_pre)
        self.assertNotIn('"memref.alloca"', results["1_pure_real_const_fold"].mlir_post)
        self.assertIn("#vdist.rat<20, 1>", results["1_pure_real_const_fold"].mlir_post)
        self.assertIn("#vdist.rat<-3, 2>", results["1b_negative_rational"].mlir_pre)
        self.assertIn("#vdist.rat<-3, 2>", results["1b_negative_rational"].mlir_post)

        # Fixture 2 vs 3: independent dists stay 2 vdist.dist ops; shared stays 1
        self.assertEqual(results["2_independent_dists"].mlir_post.count('"vdist.dist"'), 2)
        self.assertEqual(results["3_sharing_bare_assign"].mlir_post.count('"vdist.dist"'), 1)

        # Fixture 4a / 5a: uniform SAssign keeps correlation (1 vdist.dist "0..4", 0 vdist.instance)
        for corr_name in ("4a_correlated_computed_assign", "5a_correlated_add_zero"):
            compiled = results[corr_name]
            self.assertNotIn('"vdist.instance"', compiled.mlir_pre)
            self.assertNotIn('"vdist.instance"', compiled.mlir_post)
            self.assertEqual(compiled.mlir_post.count('law = "0..4"'), 1)

        # Referential transparency: t = a + 1; return t + a; == return (a + 1) + a;
        c_temp = results["4e_ref_transparent_temp"]
        c_inline = results["4f_ref_transparent_inline"]
        self.assertNotIn('"vdist.instance"', c_temp.mlir_pre)
        self.assertEqual(c_temp.mlir_post, c_inline.mlir_post)
        self.assertEqual(c_temp.mlir_post.count('law = "0..4"'), 1)

        # Explicit independence via <...>: emits vdist.instance in MLIR_pre
        # and resolves to 2 independent vdist.dist "0..4" ops in MLIR_post
        for indep_name in (
            "4b_explicit_indep_computed",
            "4c_explicit_indep_bare",
            "4d_explicit_indep_nested",
            "5b_explicit_indep_add_zero",
            "7b_vectors_componentwise_indep",
        ):
            compiled = results[indep_name]
            self.assertIn('"vdist.instance"', compiled.mlir_pre)
            self.assertNotIn('"vdist.instance"', compiled.mlir_post)
            self.assertEqual(compiled.mlir_post.count('law = "0..4"'), 2)

        self.assertEqual(results["4d_explicit_indep_nested"].mlir_pre.count('"vdist.instance"'), 2)
        self.assertEqual(results["7b_vectors_componentwise_indep"].mlir_pre.count('"vdist.instance"'), 1)

        # Fixture 8a: division by zero is never constant-folded
        self.assertIn('"vdist.div"', results["8a_failure_div_zero"].mlir_post)
        # Fixture 8c/8d: unused 1 / 0 is dropped by DCE
        self.assertIn('"vdist.div"', results["8c_failure_unused_dce"].mlir_pre)
        self.assertNotIn('"vdist.div"', results["8c_failure_unused_dce"].mlir_post)
        self.assertIn('"vdist.div"', results["8d_dead_sexpr_stmt"].mlir_pre)
        self.assertNotIn('"vdist.div"', results["8d_dead_sexpr_stmt"].mlir_post)
        # Fixture 9: shadowed 0..4 is dropped by DCE
        self.assertIn('"vdist.dist"', results["9_dead_code_and_shadowing"].mlir_pre)
        self.assertNotIn('"vdist.dist"', results["9_dead_code_and_shadowing"].mlir_post)
        # Fixture 7c: dot product present in both pre and post
        self.assertIn('"vdist.dot"', results["7c_vectors_dot_direct"].mlir_pre)
        self.assertIn('"vdist.dot"', results["7c_vectors_dot_direct"].mlir_post)

    def test_range_and_comment_parsing(self) -> None:
        for src, expected_law in (
            ("a = 0..4; return a;", 'law = "0..4"'),
            ("a = 0 .. 4; return a;", 'law = "0..4"'),
            ("a = -2..3; return a;", 'law = "-2..3"'),
            ("// comment\nb = <0..4>; // trailing\nreturn b;", 'law = "0..4"'),
        ):
            with self.subTest(src=src):
                self.assertIn(expected_law, elaborate(src))

    def test_exact_rational_literals(self) -> None:
        for literal, expected_rat in (
            ("1.5", "#vdist.rat<3, 2>"),
            ("-1.5", "#vdist.rat<-3, 2>"),
            (".5", "#vdist.rat<1, 2>"),
            ("-.5", "#vdist.rat<-1, 2>"),
            ("1.", "#vdist.rat<1, 1>"),
            ("0.1", "#vdist.rat<1, 10>"),
            ("1e-3", "#vdist.rat<1, 1000>"),
            ("2.5E+2", "#vdist.rat<250, 1>"),
            ("-3.25", "#vdist.rat<-13, 4>"),
            ("1e-6", "#vdist.rat<1, 1000000>"),
            ("0.1234567890123456789", "#vdist.rat<1234567890123456789, 10000000000000000000>"),
        ):
            with self.subTest(literal=literal):
                self.assertIn(expected_rat, elaborate(f"return {literal};"))

    def test_inline_expressions_certify(self) -> None:
        for src in (
            "return 2 - -3;",
            "a = 0..4; return a * -2;",
            "x = 2; return x-1;",
            "return 0..4 + 1;",
            "return 0..4 - 0..4;",
            "return 2 * (0..4);",
            "a = 0..4; b = <<a + 1>>; return b - a;",
            "dist = 0..4; return <dist> - dist;",
        ):
            with self.subTest(src=src):
                compiled = compile_program(src)
                res = certify(src, compiled.mlir_pre, compiled.mlir_post)
                self.assertTrue(res.certified, res.message)
                self.assertEqual(res.message, "CERTIFIED")

    def test_invalid_syntax_raises_parse_error(self) -> None:
        for bad_syntax in (
            "a = 0..4; return -a;",
            "return -(1 + 2);",
            "return -[1, 2];",
            "a = 3..3; return a;",
            "a = 4..0; return a;",
            "a = 0..1.5; return a;",
            "a = <>; return a;",
            "a = []; return 0;",
            "x = 0..4; if x < 2 { x += 1; } return x;",
            "x = 0; for i in 0..4 { x += i; } return x;",
            "function f(x) { return x; } return f(1);",
            "x = 0..4; x ?= x == 1; return x;",
            "x = 1; x ~= 1; return 0;",
        ):
            with self.subTest(bad_syntax=bad_syntax):
                with self.assertRaises(ParseError):
                    elaborate(bad_syntax)
                with self.assertRaises(ParseError):
                    roundtrip_src(bad_syntax)

    def test_type_errors_raise_elaboration_error(self) -> None:
        for bad_source in (
            "b = <u>; return b;",
            "a = 5; b = <a>; return b;",
            "return <5>;",
            "a = [0..4, 1]; b = <a>; return b;",
            "a = [1, 2]; return a / [1, 2];",
            "a = [1, 2]; a *= [1, 2]; return 0;",
            "return [1, 2];",
        ):
            with self.subTest(source=bad_source):
                with self.assertRaises(ElaborationError):
                    compile_program(bad_source)

    def test_roundtrip_extra_source_forms(self) -> None:
        for src in (
            "return 1.5;",
            "return .5;",
            "return 1e-3;",
            "return 2.5E+2;",
            "return -3.25;",
            "a = 0..4; b = <a + 1>; return b;",
        ):
            with self.subTest(src=src):
                canon = roundtrip_src(src)
                self.assertEqual(roundtrip_src(canon), canon)
                if "<" in src:
                    self.assertIn("<a + 1>", canon)

    def test_skip_mem2reg_with_instance_fails_instead_of_dropping(self) -> None:
        with self.assertRaises(PipelineError):
            compile_program("a = 0..4; b = <a>; return b - a;", skip=("mem2reg",))

    def test_cli_flags_and_exit_codes(self) -> None:
        validator_bin = find_validator_binary()

        # --compile-pre - (stdin)
        p_stdin = subprocess.run(
            [str(validator_bin), "--compile-pre", "-"],
            input="return 1e-3;",
            text=True,
            capture_output=True,
            check=False,
        )
        self.assertEqual(p_stdin.returncode, 0, p_stdin.stdout)
        self.assertIn("#vdist.rat<1, 1000>", p_stdin.stdout)

        # --compile-pre parse vs elaborate error exit codes
        p_parse_err = subprocess.run(
            [str(validator_bin), "--compile-pre", "-"],
            input="return -a;",
            text=True,
            capture_output=True,
            check=False,
        )
        self.assertEqual(p_parse_err.returncode, 2)
        self.assertTrue(p_parse_err.stdout.startswith("PARSE_ERROR:"))

        p_elab_err = subprocess.run(
            [str(validator_bin), "--compile-pre", "-"],
            input="return <5>;",
            text=True,
            capture_output=True,
            check=False,
        )
        self.assertEqual(p_elab_err.returncode, 2)
        self.assertTrue(p_elab_err.stdout.startswith("ELABORATE_ERROR:"))

        # --roundtrip-src / --roundtrip-mlir invalid input exit code 2
        with tempfile.TemporaryDirectory() as tmpdir:
            bad_file = Path(tmpdir) / "bad.txt"
            bad_file.write_text("not valid", encoding="utf-8")
            for flag in ("--roundtrip-src", "--roundtrip-mlir"):
                p_bad = subprocess.run(
                    [str(validator_bin), flag, str(bad_file)],
                    text=True,
                    capture_output=True,
                    check=False,
                )
                self.assertEqual(p_bad.returncode, 2)
                self.assertTrue(p_bad.stdout.startswith("PARSE_ERROR:"))

        # Python CLI entry point: --pre-only, --certify, and error exit codes
        out = io.StringIO()
        with redirect_stdout(out):
            rc = cli_main(["--source", "return 1;", "--pre-only"])
        self.assertEqual(rc, 0)
        self.assertIn('"vdist.return"', out.getvalue())

        out = io.StringIO()
        with redirect_stdout(out):
            rc = cli_main(["--source", "a = 0..4; b = <a>; return b - a;", "--certify"])
        self.assertEqual(rc, 0)
        self.assertIn("CERTIFIED", out.getvalue())

        err = io.StringIO()
        with redirect_stderr(err):
            rc = cli_main(["--source", "return -a;"])
        self.assertEqual(rc, 2)


if __name__ == "__main__":
    unittest.main()
