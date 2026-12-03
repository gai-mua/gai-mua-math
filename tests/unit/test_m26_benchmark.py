"""M2.6-9, acceptance A5: the skeleton-transfer benchmark is frozen and preregistered (reported at M4)."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from gaimua.method import benchmark

PREREG = Path(__file__).resolve().parents[2] / "work" / "eval" / "skeleton-transfer-v1.prereg.json"


@pytest.mark.requirement("GM-MCL-032")
def test_manifest_frozen_and_preregistered() -> None:
    rec = json.loads(PREREG.read_text(encoding="utf-8"))
    m = benchmark.frozen()
    benchmark.check_frozen(m, rec["digest"])
    assert rec["results"] is None
    assert rec["report_at"] == "M4"
    assert {h["family"] for h in m["held_out"]} == {"AuxFunction", "Amplify", "Positivity", "Bootstrap"}
    assert len({h["id"] for h in m["held_out"]}) == len(m["held_out"]) == 8


@pytest.mark.requirement("GM-MCL-032")
def test_changed_manifest_refused() -> None:
    rec = json.loads(PREREG.read_text(encoding="utf-8"))
    m = benchmark.frozen()
    for change in (
        {"budget": {**m["budget"], "kernel_checks_per_instance": 65}},
        {"held_out": m["held_out"][:7]},
        {"criteria": m["criteria"][:2]},
    ):
        changed = {**m, **change}
        with pytest.raises(ValueError, match="changed after preregistration"):
            benchmark.check_frozen(changed, rec["digest"])
        with pytest.raises(ValueError, match="changed after preregistration"):
            benchmark.check_frozen({**changed, "digest": benchmark.digest(changed)}, rec["digest"])
