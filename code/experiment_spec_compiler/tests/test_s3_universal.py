"""Tests for Stretch Goal S3 universal Isabelle history replay, codecs, and CLI."""

from __future__ import annotations

import subprocess
import sys
import unittest

from experiment_spec_compiler.pipeline import compile_program, compile_to_reg
from experiment_spec_compiler.validator import (
    certify,
    certify_reg,
    resolve_instances_verified,
    roundtrip_mlir,
    roundtrip_reg,
    roundtrip_src,
)
from tests.fixtures import POSITIVE_CORPUS


class S3UniversalTest(unittest.TestCase):
    def test_verified_resolve_instances_across_positive_corpus(self) -> None:
        for name, src in POSITIVE_CORPUS:
            with self.subTest(fixture=name):
                res = compile_program(src, verified_instances=True)
                self.assertNotIn('"vdist.instance"', res.mlir_post)
                cert = certify(src, res.mlir_pre, res.mlir_post)
                self.assertTrue(cert.certified, f"{name} failed certification: {cert.message}")

    def test_verified_history_replay_matches_cpp_pass(self) -> None:
        for src in (
            "a = 0..4; b = <a + 1>; return b - a;",
            "a = 0..4; b = <<a>>; return b - a;",
            "a = 0..4; v = [<a + 1>, a]; w = v + [1, 2]; return w * [1, 1];",
        ):
            with self.subTest(source=src):
                mlir_pre = compile_program(src, passes=("mem2reg",)).mlir_post
                cpp_resolved = compile_program(src).mlir_post
                iso_resolved = resolve_instances_verified(mlir_pre)
                self.assertNotIn('"vdist.instance"', iso_resolved)
                self.assertTrue(certify(src, mlir_pre, cpp_resolved).certified)
                self.assertTrue(certify(src, mlir_pre, iso_resolved).certified)

    def test_level3_bidirectional_codec_roundtrips(self) -> None:
        src = "a = 0..4; b = <a + 1>; return b - a;"
        c_reg = compile_to_reg(src, verified_instances=True)
        self.assertTrue(certify_reg(src, c_reg.mlir_pre, c_reg.mlir_post, c_reg.mlir_reg).certified)

        canon_src = roundtrip_src(src)
        canon_post = roundtrip_mlir(c_reg.mlir_post)
        canon_reg = roundtrip_reg(c_reg.mlir_reg)
        self.assertEqual(roundtrip_src(canon_src), canon_src)
        self.assertEqual(roundtrip_mlir(canon_post), canon_post)
        self.assertEqual(roundtrip_reg(canon_reg), canon_reg)

    def test_cli_reg_and_verified_instances_end_to_end(self) -> None:
        proc = subprocess.run(
            [
                sys.executable,
                "-m",
                "experiment_spec_compiler.cli",
                "--source",
                "a = 0..4; b = <a + 1>; return b - a;",
                "--reg",
                "--verified-instances",
                "--certify",
            ],
            text=True,
            capture_output=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)
        self.assertIn("=== MLIR_reg ===", proc.stdout)
        self.assertIn("=== Certification: CERTIFIED ===", proc.stdout)


if __name__ == "__main__":
    unittest.main()
