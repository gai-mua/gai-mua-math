"""The model files of GAI-MUA Math 1.0 and where they are (RELEASE-PLAN.md E6, D93).

The engine trains no model. Its proof experts and its meta-layer coder are open-weight models under the Apache License
2.0, used as published on the Hugging Face Hub in GGUF form; `gaimua models pull` downloads the pinned files and
checks each SHA-256 (the Hub's LFS object id). Nothing here is trusted by the kernel: every proof is checked.

Locations:
* models — `GAIMUA_MODELS`, else `~/.cache/gaimua/models`;
* llama.cpp's `llama-server` — `GAIMUA_LLAMA_SERVER`, else the workspace toolchain, else `llama-server` on the PATH.
"""

from __future__ import annotations

import hashlib
import os
import shutil
import urllib.request
from dataclasses import dataclass
from pathlib import Path

from gaimua.trace import implements

ROOT = Path(__file__).resolve().parents[3]  # the workspace (work/engine/src/gaimua → four levels up)


@dataclass(frozen=True, slots=True)
class ModelFile:
    """One pinned GGUF file of the Hub."""

    expert: str
    name: str
    repo: str
    revision: str
    file: str
    size: int
    sha256: str
    base: str

    @property
    def url(self) -> str:
        """The download URL of the file at the pinned revision."""
        return f"https://huggingface.co/{self.repo}/resolve/{self.revision}/{self.file}"


# Checked against the Hub's API on 2026-11-28 (size and LFS SHA-256 of each file at the pinned revision).
REGISTRY: tuple[ModelFile, ...] = (
    ModelFile(
        "E2",
        "Goedel-Prover-V2-8B",
        "mradermacher/Goedel-Prover-V2-8B-GGUF",
        "43fab68ec71738a75b0a84738e18b222d2d4e249",
        "Goedel-Prover-V2-8B.Q4_K_M.gguf",
        5027783936,
        "919203ed088d6260fbbe124688ca04cb3e213cf63a9ed35346c69e4bec914c02",
        "Goedel-LM/Goedel-Prover-V2-8B (Apache-2.0), base Qwen/Qwen3-8B",
    ),
    ModelFile(
        "E3",
        "BFS-Prover-V2-7B",
        "mradermacher/BFS-Prover-V2-7B-GGUF",
        "f50ff1539348cea7ffd8279a8369ba226c73effb",
        "BFS-Prover-V2-7B.Q6_K.gguf",
        6254199520,
        "36d24d2f506bb2617db6544ae90d1277c030cc7d17b9c8f449f66dfdd7b2a4a2",
        "ByteDance-Seed/BFS-Prover-V2-7B (Apache-2.0), base Qwen/Qwen2.5-Math-7B",
    ),
    ModelFile(
        "E4",
        "Qwen2.5-Coder-7B-Instruct",
        "bartowski/Qwen2.5-Coder-7B-Instruct-GGUF",
        "1f629da0c8bed16b9e50cee91c70693650e66c35",
        "Qwen2.5-Coder-7B-Instruct-Q4_K_M.gguf",
        4683074336,
        "1664fccab734674a50763490a8c6931b70e3f2f8ec10031b54806d30e5f956b6",
        "Qwen/Qwen2.5-Coder-7B-Instruct (Apache-2.0)",
    ),
)


def models_dir() -> Path:
    """The directory of the model files."""
    env = os.environ.get("GAIMUA_MODELS")
    return Path(env) if env else Path.home() / ".cache" / "gaimua" / "models"


def model_path(name: str) -> Path:
    """The file of a registered model (by its name), in the models directory."""
    m = next(x for x in REGISTRY if x.name == name)
    return models_dir() / m.file


def llama_server() -> Path:
    """llama.cpp's server executable."""
    env = os.environ.get("GAIMUA_LLAMA_SERVER")
    if env:
        return Path(env)
    for p in (
        ROOT / ".toolchain" / "llama" / "bin" / "llama-server.exe",
        ROOT / ".toolchain" / "llama" / "bin" / "llama-server",
    ):
        if p.is_file():
            return p
    found = shutil.which("llama-server")
    return Path(found) if found else ROOT / ".toolchain" / "llama" / "bin" / "llama-server"


def sha256_of(path: Path) -> str:
    """The SHA-256 of a file, read in blocks."""
    h = hashlib.sha256()
    with path.open("rb") as f:
        for b in iter(lambda: f.read(1 << 22), b""):
            h.update(b)
    return h.hexdigest()


def status(*, check_hash: bool = False) -> list[dict[str, object]]:
    """Each registered file: present, size as pinned, and (on request) SHA-256 as pinned."""
    out: list[dict[str, object]] = []
    for m in REGISTRY:
        p = models_dir() / m.file
        row: dict[str, object] = {"expert": m.expert, "model": m.name, "file": str(p), "present": p.is_file()}
        if p.is_file():
            row["size_ok"] = p.stat().st_size == m.size
            if check_hash:
                row["sha256_ok"] = sha256_of(p) == m.sha256
        out.append(row)
    return out


@implements("GM-MAT-006")
def pull(names: list[str] | None = None) -> list[str]:
    """Download the registered files (all, or those named) and check each SHA-256; a mismatch removes the download."""
    d = models_dir()
    d.mkdir(parents=True, exist_ok=True)
    done = []
    for m in REGISTRY:
        if names and m.name not in names and m.expert not in names:
            continue
        dst = d / m.file
        if dst.is_file() and dst.stat().st_size == m.size and sha256_of(dst) == m.sha256:
            done.append(f"{m.name}: present, SHA-256 as pinned")
            continue
        part = dst.with_suffix(dst.suffix + ".part")
        with urllib.request.urlopen(m.url, timeout=60) as r, part.open("wb") as f:  # noqa: S310 (https, pinned)
            shutil.copyfileobj(r, f, 1 << 22)
        if sha256_of(part) != m.sha256:
            part.unlink()
            raise ValueError(f"{m.file}: SHA-256 differs from the pinned value; the download was removed")
        part.replace(dst)
        done.append(f"{m.name}: downloaded, SHA-256 as pinned")
    return done
