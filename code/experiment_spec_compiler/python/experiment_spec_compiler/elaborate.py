"""Thin Python frontend calling Isabelle ``spec-validator --compile-pre``."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import tempfile

from experiment_spec_compiler.validate import run_validator_cli


class ParseError(ValueError):
    """Raised when source text violates the Isabelle ``SourceSyntax`` grammar."""


class ElaborationError(ValueError):
    """Raised when a parsed program fails Isabelle ``Elaborate`` static typing."""


@dataclass(frozen=True)
class ElaborationResult:
    mlir_pre: str


def elaborate(
    source: str,
    *,
    validator_bin: Path | None = None,
) -> ElaborationResult:
    """Parse and elaborate ``source`` to generic ``MLIR_pre`` via ``spec-validator``."""
    with tempfile.TemporaryDirectory() as tmpdir:
        src_path = Path(tmpdir) / "prog.v3"
        src_path.write_text(source, encoding="utf-8")
        proc = run_validator_cli(
            ["--compile-pre", str(src_path)],
            validator_bin=validator_bin,
        )

    if proc.returncode == 0:
        return ElaborationResult(mlir_pre=proc.stdout)

    output = (proc.stdout or proc.stderr).strip()
    if output.startswith("PARSE_ERROR:"):
        raise ParseError(output.removeprefix("PARSE_ERROR:").strip())
    if output.startswith("ELABORATE_ERROR:"):
        raise ElaborationError(output.removeprefix("ELABORATE_ERROR:").strip())
    raise RuntimeError(f"spec-validator --compile-pre error ({proc.returncode}): {output}")
