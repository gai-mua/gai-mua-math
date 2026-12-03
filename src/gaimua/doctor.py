"""`gaimua doctor` (RELEASE-PLAN.md E6, D93): what this machine can run, and the profile chosen for it.

Checks, each reported with what to do when it fails: Python; the Lean toolchain of `work/lean` (elan's `lean`) and
the built kernel executable; a kernel round trip (`info`); the model files (`gaimua.models`, sizes as pinned;
`--hash` also checks SHA-256); llama.cpp's `llama-server`; the GPU memory (nvidia-smi). The profile follows the GPU:
`laptop-8g` (the two proof experts one after the other), `workstation-24g` (both resident), `cpu` (E0 and the kernel
only: `prove` runs with use_models=false).
"""

from __future__ import annotations

import platform
import shutil
import subprocess
import sys
from typing import Any

from gaimua import models
from gaimua.kernel_client import KernelConfig, KernelProcess
from gaimua.trace import implements


def _gpu_mib() -> int | None:
    exe = shutil.which("nvidia-smi")
    if not exe:
        return None
    try:
        out = subprocess.run(  # noqa: S603 (a fixed tool, fixed arguments)
            [exe, "--query-gpu=memory.total", "--format=csv,noheader,nounits"],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        ).stdout
        return max(int(x) for x in out.split() if x.strip().isdigit())
    except (OSError, ValueError, subprocess.SubprocessError):
        return None


@implements("GM-MAT-013")
def profile(gpu_mib: int | None, *, models_ok: bool, llama_ok: bool) -> str:
    """The profile for the GPU memory and whether the model experts can run."""
    if not (models_ok and llama_ok) or gpu_mib is None or gpu_mib < 7000:
        return "cpu"
    return "workstation-24g" if gpu_mib >= 22000 else "laptop-8g"


@implements("GM-MAT-013")
def run(*, check_hash: bool = False) -> dict[str, Any]:
    """All checks, the profile, and whether the essentials (Python, kernel) are ready."""
    rows: list[dict[str, Any]] = []

    def add(name: str, ok: bool, detail: str, fix: str = "") -> None:  # noqa: FBT001
        rows.append({"check": name, "ok": ok, "detail": detail, **({"fix": fix} if not ok and fix else {})})

    add("python", sys.version_info >= (3, 12), platform.python_version(), "Python 3.12 or later")
    cfg = KernelConfig()
    lean = shutil.which("lean") or str(cfg.toolchain)
    add(
        "lean toolchain",
        shutil.which("lean") is not None or cfg.toolchain.exists(),
        lean,
        "install elan; `lake build` in work/lean pins leanprover/lean4:v4.36.0-rc2",
    )
    add(
        "kernel executable",
        cfg.executable.is_file(),
        str(cfg.executable),
        "cd work/lean && lake exe cache get && lake build gaimua-kernel",
    )
    if cfg.executable.is_file():
        try:
            with KernelProcess(cfg) as k:
                add("kernel round trip", bool(k.consistency_hash), f"consistency hash {k.consistency_hash[:16]}")
        except Exception as e:  # any failure is reported, not raised
            add("kernel round trip", ok=False, detail=repr(e)[:200], fix="rebuild the kernel; see work/lean/README")
    st = models.status(check_hash=check_hash)
    for r in st:
        ok = bool(r["present"]) and bool(r.get("size_ok", False)) and bool(r.get("sha256_ok", True))
        add(f"model {r['expert']} {r['model']}", ok, str(r["file"]), "gaimua models pull")
    models_ok = all(bool(r["present"]) and bool(r.get("size_ok")) for r in st if r["expert"] in ("E2", "E3"))
    llama = models.llama_server()
    llama_ok = llama.is_file()
    add("llama-server", llama_ok, str(llama), "install llama.cpp, or set GAIMUA_LLAMA_SERVER")
    gpu = _gpu_mib()
    add("gpu", gpu is not None, f"{gpu} MiB" if gpu else "no NVIDIA GPU found", "the cpu profile runs without models")
    prof = profile(gpu, models_ok=models_ok, llama_ok=llama_ok)
    essential = [r for r in rows if r["check"] in ("python", "kernel executable", "kernel round trip")]
    return {"profile": prof, "ready": all(r["ok"] for r in essential), "checks": rows}
