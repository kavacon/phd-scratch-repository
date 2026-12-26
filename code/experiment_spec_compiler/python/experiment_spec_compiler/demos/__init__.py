"""Interactive supervisor walkthrough demos for ``experiment_spec_compiler``."""

from __future__ import annotations

__all__ = ["build_demo"]


def __getattr__(name: str):
    if name == "build_demo":
        from experiment_spec_compiler.demos.walkthrough import build_demo

        return build_demo
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
