"""Thin raw-text bridge to the Isabelle/PolyML ``spec-validator`` CLI."""

from __future__ import annotations

from dataclasses import dataclass
import os
from pathlib import Path
import subprocess
import tempfile
from typing import NoReturn, Sequence


class ParseError(ValueError):
    """Raised when source text or generic MLIR fails Isabelle parsing."""


class ElaborationError(ValueError):
    """Raised when a parsed program fails Isabelle ``Elaborate`` static typing."""


@dataclass(frozen=True)
class CertificationResult:
    certified: bool
    message: str


_TOOL_CACHE: dict[str, Path] = {}


def _find_tool(
    name: str,
    env_var: str,
    build_script: str,
    *,
    error_cls: type[Exception] = FileNotFoundError,
) -> Path:
    """Locate a compiled tool binary via ``env_var`` or the standard build directory."""
    env_bin = os.environ.get(env_var)
    if env_bin:
        candidate = Path(env_bin)
        if candidate.is_file():
            return candidate
        raise error_cls(f"{env_var} does not exist: {candidate}")

    cached = _TOOL_CACHE.get(name)
    if cached is not None and cached.is_file():
        return cached

    candidate = Path(__file__).resolve().parents[3] / "build" / "experiment_spec_compiler" / name
    if candidate.is_file():
        _TOOL_CACHE[name] = candidate
        return candidate
    raise error_cls(f"{name} not found at {candidate}; run {build_script} first")


def find_validator_binary() -> Path:
    """Locate the compiled Isabelle/PolyML ``spec-validator`` binary."""
    return _find_tool(
        "spec-validator",
        "SPEC_VALIDATOR",
        "code/experiment_spec_compiler/isabelle/build_validator.sh",
    )


def run_validator_cli(
    args: Sequence[str],
    *,
    stdin: str | None = None,
    validator_bin: Path | None = None,
) -> subprocess.CompletedProcess[str]:
    """Invoke ``spec-validator`` with the given CLI arguments and optional stdin."""
    binary = validator_bin or find_validator_binary()
    return subprocess.run(
        [str(binary), *args],
        input=stdin,
        text=True,
        capture_output=True,
        check=False,
    )


def _raise_validator_error(flag: str, proc: subprocess.CompletedProcess[str]) -> NoReturn:
    output = (proc.stdout or proc.stderr).strip()
    if output.startswith("PARSE_ERROR:"):
        raise ParseError(output.removeprefix("PARSE_ERROR:").strip())
    if output.startswith("ELABORATE_ERROR:"):
        raise ElaborationError(output.removeprefix("ELABORATE_ERROR:").strip())
    raise RuntimeError(f"spec-validator {flag} error ({proc.returncode}): {output}")


def elaborate(source: str, *, validator_bin: Path | None = None) -> str:
    """Parse and elaborate ``source`` to generic ``MLIR_pre`` via ``spec-validator``."""
    proc = run_validator_cli(
        ["--compile-pre", "-"],
        stdin=source,
        validator_bin=validator_bin,
    )
    if proc.returncode == 0:
        return proc.stdout
    _raise_validator_error("--compile-pre", proc)


def _run_certify(
    flag: str,
    file_contents: tuple[tuple[str, str], ...],
    *,
    validator_bin: Path | None = None,
) -> CertificationResult:
    with tempfile.TemporaryDirectory() as tmpdir:
        root = Path(tmpdir)
        paths: list[str] = []
        for filename, content in file_contents:
            path = root / filename
            path.write_text(content, encoding="utf-8")
            paths.append(str(path))

        proc = run_validator_cli([flag, *paths], validator_bin=validator_bin)

    output = (proc.stdout or proc.stderr).strip()
    if proc.returncode == 0:
        return CertificationResult(certified=True, message=output or "CERTIFIED")
    if proc.returncode == 1:
        return CertificationResult(certified=False, message=output or "REJECTED")
    _raise_validator_error(flag, proc)


def certify(
    source: str,
    mlir_pre: str,
    mlir_post: str,
    *,
    validator_bin: Path | None = None,
) -> CertificationResult:
    """Certify raw ``(source, mlir_pre, mlir_post)`` via ``spec-validator --certify``."""
    return _run_certify(
        "--certify",
        (("prog.v3", source), ("pre.mlir", mlir_pre), ("post.mlir", mlir_post)),
        validator_bin=validator_bin,
    )


def certify_reg(
    source: str,
    mlir_pre: str,
    mlir_post: str,
    mlir_reg: str,
    *,
    validator_bin: Path | None = None,
) -> CertificationResult:
    """Certify raw ``(source, mlir_pre, mlir_post, mlir_reg)`` via ``spec-validator --certify-reg``."""
    return _run_certify(
        "--certify-reg",
        (
            ("prog.v3", source),
            ("pre.mlir", mlir_pre),
            ("post.mlir", mlir_post),
            ("reg.mlir", mlir_reg),
        ),
        validator_bin=validator_bin,
    )


def _run_stdin_transform(
    flag: str,
    text: str,
    *,
    validator_bin: Path | None = None,
) -> str:
    proc = run_validator_cli([flag, "-"], stdin=text, validator_bin=validator_bin)
    if proc.returncode == 0:
        return proc.stdout
    _raise_validator_error(flag, proc)


def roundtrip_src(source: str, *, validator_bin: Path | None = None) -> str:
    """Parse and canonically reprint ``v3`` source via ``spec-validator --roundtrip-src``."""
    return _run_stdin_transform("--roundtrip-src", source, validator_bin=validator_bin)


def roundtrip_mlir(mlir_text: str, *, validator_bin: Path | None = None) -> str:
    """Parse and canonically reprint generic ``vdist`` MLIR via ``spec-validator --roundtrip-mlir``."""
    return _run_stdin_transform("--roundtrip-mlir", mlir_text, validator_bin=validator_bin)


def roundtrip_reg(reg_text: str, *, validator_bin: Path | None = None) -> str:
    """Parse and canonically reprint generic ``vreg`` MLIR via ``spec-validator --roundtrip-reg``."""
    return _run_stdin_transform("--roundtrip-reg", reg_text, validator_bin=validator_bin)


def emit_circuit(mlir_reg: str, *, validator_bin: Path | None = None) -> str:
    """Lower generic ``vreg`` MLIR to OpenQASM 2.0 via ``spec-validator --emit-circuit``."""
    return _run_stdin_transform("--emit-circuit", mlir_reg, validator_bin=validator_bin)


def roundtrip_circuit(qasm2_text: str, *, validator_bin: Path | None = None) -> str:
    """Parse and canonically reprint OpenQASM 2.0 via ``spec-validator --roundtrip-circuit``."""
    return _run_stdin_transform("--roundtrip-circuit", qasm2_text, validator_bin=validator_bin)


def certify_circuit(
    source: str,
    mlir_pre: str,
    mlir_post: str,
    mlir_reg: str,
    qasm2_text: str,
    *,
    validator_bin: Path | None = None,
) -> CertificationResult:
    """Certify raw ``(source, mlir_pre, mlir_post, mlir_reg, qasm2)`` via ``spec-validator --certify-circuit``."""
    return _run_certify(
        "--certify-circuit",
        (
            ("prog.v3", source),
            ("pre.mlir", mlir_pre),
            ("post.mlir", mlir_post),
            ("reg.mlir", mlir_reg),
            ("circ.qasm", qasm2_text),
        ),
        validator_bin=validator_bin,
    )


def resolve_instances_verified(mlir_text: str, *, validator_bin: Path | None = None) -> str:
    """Run the universally proved Isabelle SSA history-replay pass on generic ``vdist`` MLIR."""
    return _run_stdin_transform(
        "--resolve-instances-verified",
        mlir_text,
        validator_bin=validator_bin,
    )
