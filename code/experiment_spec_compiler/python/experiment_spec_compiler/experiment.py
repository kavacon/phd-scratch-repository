"""CLI entry point for ``experiment_spec_compiler``."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys

from experiment_spec_compiler.pipeline import REWRITE_SPINE_PASSES, compile_program


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Compile a Syntax.thy program to vdist MLIR.")
    source_group = parser.add_mutually_exclusive_group(required=True)
    source_group.add_argument("--source", help="Inline Syntax.thy source string.")
    source_group.add_argument("--file", type=Path, help="Path to a Syntax.thy source file.")
    parser.add_argument(
        "--skip",
        nargs="*",
        default=[],
        choices=REWRITE_SPINE_PASSES,
        help="Spine passes to switch off.",
    )
    parser.add_argument(
        "--rewrites",
        action="store_true",
        help="Enable Stage 3 strict_op-sound algebraic rewrites (--vdist-rewrites).",
    )
    parser.add_argument("--pre-only", action="store_true", help="Print only MLIR_pre and exit.")
    parser.add_argument("--stages", action="store_true", help="Print intermediate IR after each pass.")
    args = parser.parse_args(argv)

    source = args.source if args.source is not None else args.file.read_text(encoding="utf-8")
    if args.pre_only:
        res = compile_program(source, passes=())
        sys.stdout.write(res.mlir_pre)
        return 0

    res = compile_program(source, skip=args.skip, rewrites=args.rewrites, record_stages=args.stages)
    print("=== MLIR_pre ===")
    print(res.mlir_pre, end="")
    if args.stages:
        for name, ir in res.stages:
            print(f"=== after --{name} ===")
            print(ir, end="")
    print("=== MLIR_post ===")
    print(res.mlir_post, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
