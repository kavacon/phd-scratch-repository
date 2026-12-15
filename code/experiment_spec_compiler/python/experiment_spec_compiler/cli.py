"""CLI entry point for ``experiment_spec_compiler``."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys

from experiment_spec_compiler.pipeline import REWRITE_SPINE_PASSES, PipelineError, compile_program
from experiment_spec_compiler.validator import ElaborationError, ParseError, certify, elaborate


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Compile a v3 program to generic vdist MLIR.")
    source_group = parser.add_mutually_exclusive_group(required=True)
    source_group.add_argument("--source", help="Inline v3 source string.")
    source_group.add_argument("--file", type=Path, help="Path to a v3 source file.")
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
    parser.add_argument("--pre-only", action="store_true", help="Print only generic MLIR_pre and exit.")
    parser.add_argument("--stages", action="store_true", help="Print intermediate IR after each pass.")
    parser.add_argument("--certify", action="store_true", help="Run spec-validator --certify on the result.")
    args = parser.parse_args(argv)

    try:
        source = args.source if args.source is not None else args.file.read_text(encoding="utf-8")
        if args.pre_only:
            sys.stdout.write(elaborate(source))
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
        if args.certify:
            cert = certify(source, res.mlir_pre, res.mlir_post)
            print(f"=== Certification: {cert.message} ===")
            return 0 if cert.certified else 1
        return 0
    except (ParseError, ElaborationError) as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 2
    except (PipelineError, FileNotFoundError, OSError) as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
