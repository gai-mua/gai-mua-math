"""Shared helpers of the repository's gates: paths and the pinned Lean toolchain.

The layout is the one the paper's Appendix A prints: the Lean development in `lean/`, the package at the root, the
reproduction drivers in `reproduce/`, the records in `out/software/`.
"""
from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
PROJ = Path(__file__).resolve().parents[1]              # the root of the repository
LEAN = PROJ / "lean"
DATA = PROJ / "data"
OUT = PROJ / "out" / "software"
TOOLCHAIN = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0-rc2"


def lean_env() -> dict[str, str]:
    env = dict(os.environ)
    env["PATH"] = str(TOOLCHAIN / "bin") + os.pathsep + env.get("PATH", "")
    env["PYTHONIOENCODING"] = "utf-8"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    return env


def run(cmd: list[str], cwd: Path, env: dict[str, str] | None = None, timeout: int = 3600,
        input_text: str | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, cwd=cwd, env=env or lean_env(), capture_output=True, text=True, encoding="utf-8",
                          errors="replace", timeout=timeout, input=input_text)


def lake(args: list[str], timeout: int = 3600) -> subprocess.CompletedProcess[str]:
    return run([str(TOOLCHAIN / "bin" / "lake"), *args], LEAN, timeout=timeout)


def setup_stdout() -> None:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")  # type: ignore[attr-defined]
