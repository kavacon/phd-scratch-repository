"""Shared test corpus and MLIR round-trip assertion helpers."""

from __future__ import annotations

import unittest

from experiment_spec_compiler.validator import roundtrip_mlir

POSITIVE_CORPUS: list[tuple[str, str]] = [
    ("1_pure_real_const_fold", "x = 2 + 3; return x * 4;"),
    ("1b_negative_rational", "return -1.5;"),
    ("2_independent_dists", "a = 0..4; b = 0..4; return a - b;"),
    ("3_sharing_bare_assign", "a = 0..4; b = a; return a - b;"),
    ("4a_correlated_computed_assign", "a = 0..4; b = a + 1; return b - a;"),
    ("4b_explicit_indep_computed", "a = 0..4; b = <a + 1>; return b - a;"),
    ("4c_explicit_indep_bare", "a = 0..4; b = <a>; return b - a;"),
    ("4d_explicit_indep_nested", "a = 0..4; b = <<a>>; return b - a;"),
    ("4e_ref_transparent_temp", "a = 0..4; t = a + 1; return t + a;"),
    ("4f_ref_transparent_inline", "a = 0..4; return (a + 1) + a;"),
    ("5a_correlated_add_zero", "a = 0..4; b = a + 0; return b - a;"),
    ("5b_explicit_indep_add_zero", "a = 0..4; b = <a + 0>; return b - a;"),
    ("6a_update_add", "a = 0..4; b = a; a += 1; return a - b;"),
    ("6b_update_sub_mul_div", "a = 0..4; b = a; a -= 1; a *= 2; a /= 3; return a - b;"),
    (
        "7a_vectors_ops_and_dot",
        "a = 0..4; b = 0..8; c = [a, 2]; d = [b, 3]; "
        "e = (c + d) - [1, 1]; f = (2 * e) / 2; return f * [1, 1];",
    ),
    (
        "7b_vectors_componentwise_indep",
        "a = 0..4; v = [<a + 1>, a]; w = v + [1, 2]; return w * [1, 1];",
    ),
    ("7c_vectors_dot_direct", "a = 0..4; b = 0..8; return [a, 1] * [b, 2];"),
    ("7d_singleton_vector", "a = 0..4; v = [a]; return v * [2];"),
    ("8a_failure_div_zero", "return 1 / 0;"),
    ("8b_failure_div_dist", "a = 0..4; return 1 / a;"),
    ("8c_failure_unused_dce", "z = 1 / 0; return 5;"),
    ("8d_dead_sexpr_stmt", "1 / 0; return 5;"),
    ("9_dead_code_and_shadowing", "x = 0..4; x = 5; return x;"),
]


def assert_mlir_roundtrips(test_case: unittest.TestCase, mlir_text: str) -> str:
    """Assert generic MLIR parses, prints canonically, and round-trips idempotently."""
    canon = roundtrip_mlir(mlir_text)
    test_case.assertEqual(canon, mlir_text.rstrip() + "\n")
    test_case.assertEqual(roundtrip_mlir(canon), canon)
    return canon
