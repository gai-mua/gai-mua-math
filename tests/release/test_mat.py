"""The clauses of the extension MAT (GAI-MUA Math 1.0) that need no kernel: acceptance, model pinning, reflection,
the atom language of generated code, masked names. The kernel-bound clauses are tested in test_moe.py."""

from __future__ import annotations

import hashlib
import io
from pathlib import Path
from typing import Any

import pytest

from gaimua import models
from gaimua.discover import codegen, meta, moe, synth4


@pytest.mark.requirement("GM-MAT-003")
def test_acceptance_is_the_kernels_check_alone() -> None:
    assert moe.accept({"tag": "Success"})
    for reply in ({"tag": "Rejection"}, {"tag": "Timeout"}, {}, {"tag": "success"}):
        assert not moe.accept(reply)


@pytest.mark.requirement("GM-MAT-006")
def test_a_model_file_whose_digest_differs_is_removed(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    good = b"weights"
    pinned = models.ModelFile(
        "E9", "Probe", "x/y", "0" * 40, "probe.gguf", len(good), hashlib.sha256(good).hexdigest(), "test"
    )
    monkeypatch.setattr(models, "REGISTRY", (pinned,))
    monkeypatch.setenv("GAIMUA_MODELS", str(tmp_path))

    def serve(data: bytes) -> Any:
        return lambda *_a, **_k: io.BytesIO(data)

    monkeypatch.setattr(models.urllib.request, "urlopen", serve(b"tampered"))
    with pytest.raises(ValueError, match="SHA-256"):
        models.pull()
    assert not any(tmp_path.iterdir())
    monkeypatch.setattr(models.urllib.request, "urlopen", serve(good))
    assert models.pull() == ["Probe: downloaded, SHA-256 as pinned"]
    assert (tmp_path / "probe.gguf").read_bytes() == good


@pytest.mark.requirement("GM-MAT-007")
def test_reflection_returns_typed_unverified_meta_obstacles() -> None:
    records = [
        {
            "atom": "tactic.step",
            "inputs": {"premise": "Nat.foo"},
            "outcome": "Failure",
            "error": "unknown identifier `Nat.foo`",
            "seconds": 1.0,
        },
        {
            "atom": "tactic.step",
            "inputs": {"premise": "Nat.foo"},
            "outcome": "Failure",
            "error": "unknown identifier `Nat.foo`",
            "seconds": 1.0,
        },
        {"atom": "tactic.step", "inputs": {"premise": "Nat.bar"}, "outcome": "Success", "seconds": 1.0},
    ]
    obs = meta.reflect(records, known_namespaces=["Mathlib.Nat.foo"])
    assert obs
    kinds = {o.kind for o in obs}
    assert "error-template" in kinds
    template = next(o for o in obs if o.kind == "error-template")
    assert template.finding["slot_values"] == ["Nat.foo"]
    assert template.repairs  # hypotheses offered
    assert all(o.verified is None for o in obs)  # none is kept before an intervention confirms it


@pytest.mark.requirement("GM-MAT-008")
def test_generated_code_outside_the_atom_language_is_refused() -> None:
    ok = "def f(x):\n    return x + 1\n"
    assert codegen.check_source(ok, "f", ["x"]) == (True, "ok")
    refused = [
        "import os\ndef f(x):\n    return os.getcwd()\n",
        "def f(x):\n    return eval(x)\n",
        "def f(x):\n    return x.__class__\n",
        "def f(x):\n    global y\n    return x\n",
        "def f(x):\n    return x\ndef g(x):\n    return x\n",
        "def f(y):\n    return y\n",
    ]
    for src in refused:
        assert codegen.check_source(src, "f", ["x"])[0] is False, src


@pytest.mark.requirement("GM-MAT-009")
def test_a_proof_naming_a_masked_theorem_is_refused() -> None:
    masked = {"wall_m1p2", "RSLTheory.bit_by_hasse"}
    assert synth4._names_masked("by\n  exact wall_m1p2 h", masked)
    assert synth4._names_masked("by simpa using RSLTheory.bit_by_hasse", masked)
    assert not synth4._names_masked("by exact wall_m1p2' h", masked)
    assert not synth4._names_masked("by simp", masked)
