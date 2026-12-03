"""The clauses of the extension MAT on the engine-general M5 capabilities: the rising-sea loop, abstraction from
discovered structure, and the capability registry."""

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest

from gaimua.discover import capabilities, rsl, structure


def _profile(*, closes_after_admission: bool) -> rsl.Profile:
    def route(_onf: rsl.ONF, masked: set[str]) -> dict[str, Any]:
        ok = closes_after_admission and "bridge" not in masked
        return {"ok": ok, "status": "Success" if ok else "Open", "kernel": "receipt" if ok else None}

    op = rsl.Operator(
        "G1",
        "bridge",
        applies=lambda _o: True,
        predict=lambda _o: {"improves": True, "proposal": {"bridge"}},
    )
    return rsl.Profile(
        "probe", "target", route=route, triage=lambda _o: "extend", operators=[op], admit=lambda p, m: set(p) & m
    )


@pytest.mark.requirement("GM-MAT-010")
def test_an_obstruction_closes_only_when_its_route_succeeds_after_the_admission() -> None:
    onf = rsl.ONF("W", "B", "positivity", distance=0.5)
    open_tide = rsl.Tide(_profile(closes_after_admission=False))
    rep = open_tide.run([onf], masked={"bridge"})
    assert open_tide.log[0].stages["1_obstruction"]["missing"] == "positivity"
    assert rep["closed"] == 0
    assert not rep["aha"]
    assert rep["residuals"] == [{"world": "W", "missing": "positivity", "triage": "extend", "fields": {}}]
    tide = rsl.Tide(_profile(closes_after_admission=True))
    rep = tide.run([onf], masked={"bridge"})
    assert rep["closed"] == 1
    assert rep["residuals"] == []
    assert rep["aha"] == [
        {
            "obstruction": "W/positivity",
            "removed_by": "G1",
            "admitted": ["bridge"],
            "status": "Success",
            "kernel": "receipt",
        }
    ]


def _rec(name: str, *, definite: bool, **fields: bool) -> dict[str, Any]:
    return {"name": name, "fields": {"definite_everywhere_on_samples": definite, **fields}}


@pytest.mark.requirement("GM-MAT-011")
def test_a_primitive_needs_two_positive_instances_and_records_its_fields() -> None:
    one = _rec("tl4", definite=True, symmetric=True)
    assert structure.abstract([one]) is None
    assert structure.abstract([one, _rec("tl4", definite=True, symmetric=True)]) is None
    prim = structure.abstract(
        [
            _rec("tl4", definite=True, symmetric=True, det_sign_const=True, integral=True),
            _rec("htx3", definite=True, symmetric=True, det_sign_const=True, integral=False),
            _rec("so", definite=False, symmetric=True, det_sign_const=False, integral=True),
        ]
    )
    assert prim is not None
    assert prim["instances"] == ["htx3", "tl4"]
    assert prim["refuted_by"] == ["so"]
    assert "integral" in prim["dropped_as_not_common"]
    assert "det_sign_const" in prim["separating"]
    assert "symmetric" not in prim["separating"]


@pytest.mark.requirement("GM-MAT-012")
def test_the_registry_check_refuses_unresolved_entries(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    lib = tmp_path / "work" / "lean" / "GaiMua" / "Research" / "StandardConjectures"
    lib.mkdir(parents=True)
    (lib / "Probe.lean").write_text("theorem foo : True := trivial\n", encoding="utf-8")
    good = {"id": "g", "tier": "engine-general", "module": "gaimua.discover.rsl", "lean": [capabilities.R + "P.foo"]}
    monkeypatch.setattr(capabilities, "REGISTRY", [good])
    assert capabilities.check(tmp_path)["ok"]
    for bad in (
        {**good, "lean": [capabilities.R + "P.bar"]},
        {**good, "module": "gaimua.discover.no_such_module"},
        {**good, "tier": "general"},
    ):
        monkeypatch.setattr(capabilities, "REGISTRY", [bad])
        assert not capabilities.check(tmp_path)["ok"], bad
