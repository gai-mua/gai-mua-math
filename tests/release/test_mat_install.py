"""The clauses of the extension MAT on installation and on the results of a release: the profile `gaimua doctor`
chooses, and the results record of the ablation."""

from __future__ import annotations

from typing import Any

import pytest

from gaimua import doctor
from gaimua.eval import results


@pytest.mark.requirement("GM-MAT-013")
def test_no_profile_routes_a_model_expert_that_is_absent() -> None:
    assert doctor.profile(24576, models_ok=True, llama_ok=True) == "workstation-24g"
    assert doctor.profile(8192, models_ok=True, llama_ok=True) == "laptop-8g"
    assert doctor.profile(24576, models_ok=False, llama_ok=True) == "cpu"
    assert doctor.profile(24576, models_ok=True, llama_ok=False) == "cpu"
    assert doctor.profile(None, models_ok=True, llama_ok=True) == "cpu"
    assert doctor.profile(4096, models_ok=True, llama_ok=True) == "cpu"


@pytest.mark.requirement("GM-MAT-013")
def test_every_failed_check_carries_its_remedy(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(doctor.models, "status", lambda **_k: [])
    monkeypatch.setattr(doctor, "_gpu_mib", lambda: None)
    rep = doctor.run()
    failed = [r for r in rep["checks"] if not r["ok"]]
    assert failed
    assert all(r.get("fix") for r in failed)
    assert rep["profile"] == "cpu"


def _run(proved: list[str], targets: list[str]) -> dict[str, Any]:
    return {
        "config": "probe",
        "experts": {"E0": True},
        "seconds": 10.0,
        "proved": proved,
        "timeline": [{"step": "phase G", "kernel_calls": 7}, {"step": "phase S", "kernel_calls": 3}],
        "results": {t: {"proved": t in proved, "tried": [{"how": "closer", "proved": t in proved}]} for t in targets},
    }


@pytest.mark.requirement("GM-MAT-014")
def test_every_target_stays_visible_with_a_denominator() -> None:
    targets = ["a", "b", "c"]
    c = results.configuration(_run(["b"], targets), targets)
    assert [o["target"] for o in c["outcomes"]] == targets
    assert c["proved"] == {"count": 1, "of": 3}
    assert c["kernel_calls"] == 10
    assert c["outcomes"][1]["how"] == "closer"
    assert results.compare(c, ["a", "b"], targets)["only_archived"] == ["a"]


@pytest.mark.requirement("GM-MAT-014")
def test_a_configuration_that_drops_a_target_or_miscounts_is_refused() -> None:
    targets = ["a", "b", "c"]
    dropped = _run(["b"], targets)
    del dropped["results"]["c"]
    with pytest.raises(results.ResultsError, match="without an outcome"):
        results.configuration(dropped, targets)
    miscounted = _run(["b"], targets) | {"proved": ["a", "b"]}
    with pytest.raises(results.ResultsError, match="disagrees"):
        results.configuration(miscounted, targets)
