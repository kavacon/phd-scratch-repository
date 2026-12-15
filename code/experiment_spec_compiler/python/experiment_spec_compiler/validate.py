"""Thin raw-text bridge to the Isabelle/PolyML ``spec-validator`` CLI."""

from __future__ import annotations

from dataclasses import dataclass
import os
from pathlib import Path
import subprocess
import tempfile
from typing import Sequence


@dataclass(frozen=True)
class CertificationResult:
    certified: bool
    message: str


def find_validator_binary() -> Path:
    """Locate the compiled Isabelle/PolyML ``spec-validator`` binary."""
    env_bin = os.environ.get("SPEC_VALIDATOR")
    if env_bin:
        candidate = Path(env_bin)
        if candidate.is_file():
            return candidate
        raise FileNotFoundError(f"SPEC_VALIDATOR does not exist: {candidate}")
    candidate = (
        Path(__file__).resolve().parents[3]
        / "build"
        / "experiment_spec_compiler"
        / "spec-validator"
    )
    if candidate.is_file():
        return candidate
    raise FileNotFoundError(f"spec-validator not found at {candidate}")


def run_validator_cli(
    args: Sequence[str],
    *,
    validator_bin: Path | None = None,
) -> subprocess.CompletedProcess[str]:
    """Invoke ``spec-validator`` with the given CLI arguments."""
    binary = validator_bin or find_validator_binary()
    return subprocess.run(
        [str(binary), *args],
        text=True,
        capture_output=True,
        check=False,
    )


def certify(
    source: str,
    mlir_pre: str,
    mlir_post: str,
    *,
    validator_bin: Path | None = None,
) -> CertificationResult:
    """Certify raw ``(source, mlir_pre, mlir_post)`` via ``spec-validator --certify``."""
    with tempfile.TemporaryDirectory() as tmpdir:
        root = Path(tmpdir)
        src_path = root / "prog.v3"
        pre_path = root / "pre.mlir"
        post_path = root / "post.mlir"
        src_path.write_text(source, encoding="utf-8")
        pre_path.write_text(mlir_pre, encoding="utf-8")
        post_path.write_text(mlir_post, encoding="utf-8")

        proc = run_validator_cli(
            ["--certify", str(src_path), str(pre_path), str(post_path)],
            validator_bin=validator_bin,
        )

    output = (proc.stdout or proc.stderr).strip()
    if proc.returncode == 0:
        return CertificationResult(certified=True, message=output or "CERTIFIED")
    if proc.returncode == 1:
        return CertificationResult(certified=False, message=output or "REJECTED")
    raise RuntimeError(f"spec-validator error ({proc.returncode}): {output}")


def _roundtrip_file(
    flag: str,
    text: str,
    filename: str,
    *,
    validator_bin: Path | None = None,
) -> str:
    with tempfile.TemporaryDirectory() as tmpdir:
        path = Path(tmpdir) / filename
        path.write_text(text, encoding="utf-8")
        proc = run_validator_cli([flag, str(path)], validator_bin=validator_bin)
    if proc.returncode == 0:
        return proc.stdout
    output = (proc.stdout or proc.stderr).strip()
    raise RuntimeError(f"spec-validator {flag} error ({proc.returncode}): {output}")


def roundtrip_src(source: str, *, validator_bin: Path | None = None) -> str:
    """Parse and canonically reprint ``v3`` source via ``spec-validator --roundtrip-src``."""
    return _roundtrip_file("--roundtrip-src", source, "prog.v3", validator_bin=validator_bin)


def roundtrip_mlir(mlir_text: str, *, validator_bin: Path | None = None) -> str:
    """Parse and canonically reprint generic MLIR via ``spec-validator --roundtrip-mlir``."""
    return _roundtrip_file("--roundtrip-mlir", mlir_text, "prog.mlir", validator_bin=validator_bin)
