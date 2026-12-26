"""CLI entry point for ``experiment_spec_compiler``."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys

from experiment_spec_compiler.circuit_eval import CircuitValidationError
from experiment_spec_compiler.pipeline import (
    REWRITE_SPINE_PASSES,
    PipelineError,
    compile_program,
    compile_to_circuit,
    compile_to_reg,
)
from experiment_spec_compiler.validator import (
    ElaborationError,
    ParseError,
    certify,
    certify_circuit,
    certify_reg,
    elaborate,
)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Compile a v3 program to generic vdist or vreg MLIR.")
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
        help="Enable Stage 3/4 strict_op-sound algebraic rewrites (--vdist-rewrites).",
    )
    parser.add_argument("--pre-only", action="store_true", help="Print only generic MLIR_pre and exit.")
    parser.add_argument("--reg", action="store_true", help="Lower post-IR to finite-width generic vreg MLIR (S2).")
    parser.add_argument("--circuit", action="store_true", help="Emit OpenQASM 2.0 circuit from vreg MLIR (S4).")
    parser.add_argument(
        "--circuit-backend",
        choices=("pyzx", "voqc"),
        default="pyzx",
        help="Circuit optimization/verification backend for --circuit (default: pyzx).",
    )
    parser.add_argument(
        "--optimize-circuit",
        action="store_true",
        help="Run the selected circuit backend optimizer and equivalence check on --circuit.",
    )
    parser.add_argument("--strategy", choices=("lazy", "eager"), default="lazy", help="S2 vreg.release schedule strategy.")
    parser.add_argument("--budget", type=int, default=None, help="Optional positive finite qubit budget for S2.")
    parser.add_argument(
        "--verified-instances",
        action="store_true",
        help="Use universally verified Isabelle history replay (--resolve-instances-verified).",
    )
    parser.add_argument("--stages", action="store_true", help="Print intermediate IR after each pass.")
    parser.add_argument("--certify", action="store_true", help="Run spec-validator certification on the result.")
    args = parser.parse_args(argv)

    try:
        source = args.source if args.source is not None else args.file.read_text(encoding="utf-8")
        if args.pre_only:
            sys.stdout.write(elaborate(source))
            return 0

        if args.circuit:
            res = compile_to_circuit(
                source,
                skip=args.skip,
                rewrites=args.rewrites,
                strategy=args.strategy,
                budget=args.budget,
                verified_instances=args.verified_instances,
                record_stages=args.stages,
                optimize_circuit=args.optimize_circuit,
                circuit_backend=args.circuit_backend,
            )
            print("=== MLIR_pre ===")
            print(res.mlir_pre, end="")
            if args.stages:
                for name, ir in res.stages:
                    print(f"=== after --{name} ===")
                    print(ir, end="")
            print("=== MLIR_post ===")
            print(res.mlir_post, end="")
            print("=== MLIR_reg ===")
            print(res.mlir_reg, end="")
            print("=== Circuit (OpenQASM 2.0) ===")
            print(res.qasm2, end="")
            if res.optimized_qasm2 is not None:
                print(
                    f"=== Optimized Circuit ({res.circuit_backend}, "
                    f"trusted_in_coq={res.circuit_trusted_in_coq}) ==="
                )
                print(res.optimized_qasm2, end="")
            if res.metrics is not None:
                print(
                    f"=== Circuit Metrics: qubits={res.metrics.qubits} "
                    f"gates={res.metrics.total_gates} 2q={res.metrics.two_qubit_gates} "
                    f"t={res.metrics.t_gates} depth={res.metrics.depth} ==="
                )
            if res.opt_metrics is not None:
                print(
                    f"=== Optimized Metrics: qubits={res.opt_metrics.qubits} "
                    f"gates={res.opt_metrics.total_gates} 2q={res.opt_metrics.two_qubit_gates} "
                    f"t={res.opt_metrics.t_gates} depth={res.opt_metrics.depth} ==="
                )
            if res.equiv is not None:
                print(
                    f"=== Circuit Equivalence ({res.equiv.method}): "
                    f"{res.equiv.equivalent} ({res.equiv.details}) ==="
                )
            if args.certify:
                cert = certify_circuit(source, res.mlir_pre, res.mlir_post, res.mlir_reg, res.qasm2)
                print(f"=== Certification: {cert.message} ===")
                return 0 if cert.certified else 1
            return 0

        if args.reg:
            res = compile_to_reg(
                source,
                skip=args.skip,
                rewrites=args.rewrites,
                strategy=args.strategy,
                budget=args.budget,
                verified_instances=args.verified_instances,
                record_stages=args.stages,
            )
            print("=== MLIR_pre ===")
            print(res.mlir_pre, end="")
            if args.stages:
                for name, ir in res.stages:
                    print(f"=== after --{name} ===")
                    print(ir, end="")
            print("=== MLIR_post ===")
            print(res.mlir_post, end="")
            print("=== MLIR_reg ===")
            print(res.mlir_reg, end="")
            if args.certify:
                cert = certify_reg(source, res.mlir_pre, res.mlir_post, res.mlir_reg)
                print(f"=== Certification: {cert.message} ===")
                return 0 if cert.certified else 1
            return 0

        res = compile_program(
            source,
            skip=args.skip,
            rewrites=args.rewrites,
            verified_instances=args.verified_instances,
            record_stages=args.stages,
        )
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
    except (PipelineError, CircuitValidationError, NotImplementedError, ValueError, FileNotFoundError, OSError) as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
