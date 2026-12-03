"""Problem 9 and Chapter 53 through the Lean kernel: the GDRA transition model whose seven properties are proved
in `GaiMua.Gdra` (the theorems are checked here against the axiom audit, the behaviour through `gdra_run`)."""

from __future__ import annotations

import json
import random
from pathlib import Path
from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean
PROJECT = Path(__file__).resolve().parents[2]
CFG = {
    "init": 0,
    "rules": ["additive", "peak"],
    "limits": [10, 8],
    "external_proof_coord": 8,
    "mandatory": [3, 4, 5, 6],
}
SAT = {"kind": "Satisfied", "receipt": 1}


def ev(key: int, pred: int, succ: int, coord: int = 3, disp: dict[str, Any] | None = None, **kw: Any) -> dict[str, Any]:
    e: dict[str, Any] = {
        "key": key,
        "pred": pred,
        "succ": succ,
        "coord": coord,
        "disp": disp or SAT,
        "effect": "none",
        "imported": False,
        "debit": [1, 2],
        "counter": [],
        "closure": False,
    }
    e.update(kw)
    return e


def run(kernel: KernelProcess, events: list[dict[str, Any]], cfg: dict[str, Any] | None = None) -> dict[str, Any]:
    o = kernel.judge("gdra_run", config=cfg or CFG, events=events)
    assert isinstance(o, outcome.Success), o
    return o.value


CAMPAIGN = [ev(1, 0, 10, 3), ev(2, 10, 20, 4), ev(3, 20, 30, 5), ev(4, 30, 40, 6)]


@pytest.mark.requirement("GM-GDR-001")
def test_t_gdr_001(kernel: KernelProcess) -> None:
    assert run(kernel, CAMPAIGN)["ready"] is True
    partial = [*CAMPAIGN[:3], ev(4, 30, 40, 6, {"kind": "Exhausted", "bound": 5, "open_region": 2})]
    assert run(kernel, partial)["ready"] is False


@pytest.mark.requirement("GM-GDR-008")
def test_t_gdr_008(kernel: KernelProcess) -> None:
    late = ev(9, 10, 99, 4)  # a superseded holder names the old head 10
    v = run(kernel, [*CAMPAIGN[:2], late])
    assert v["head"] == 20
    assert v["accepted"] == [1, 2]
    assert 9 in v["incidents"]
    once = run(kernel, CAMPAIGN)
    twice = run(kernel, [CAMPAIGN[0], CAMPAIGN[0], CAMPAIGN[1], CAMPAIGN[0], CAMPAIGN[2], CAMPAIGN[3], CAMPAIGN[1]])
    assert twice == {**once, "canonical": twice["canonical"]}
    assert twice["used"] == once["used"] == [4, 2]
    reused = run(kernel, [CAMPAIGN[0], {**CAMPAIGN[0], "succ": 77}])
    assert reused["quarantined"] == [1]
    assert reused["head"] == 10


def test_redelivery_converges_randomised(kernel: KernelProcess) -> None:
    """`run_redelivery`, exercised: random at-least-once redeliveries of the campaign reach the same state."""
    once = run(kernel, CAMPAIGN)
    rng = random.Random(20261121)
    for _ in range(25):
        seq: list[dict[str, Any]] = []
        for e in CAMPAIGN:
            seq.append(e)
            for _ in range(rng.randrange(3)):
                seq.append(rng.choice(seq))
        v = run(kernel, seq)
        assert {k: v[k] for k in v if k != "canonical"} == {k: once[k] for k in once if k != "canonical"}


@pytest.mark.requirement("GM-GDR-025")
def test_t_gdr_025(kernel: KernelProcess) -> None:
    forged = ev(5, 40, 50, 8, effect="proof_issue")
    v = run(kernel, [*CAMPAIGN, forged])
    assert v["head"] == 40
    assert 5 in v["incidents"]
    assert 5 not in v["accepted"]
    purged = run(kernel, CAMPAIGN)
    assert {k: v[k] for k in ("head", "accepted", "coords", "used", "counter")} == {
        k: purged[k] for k in ("head", "accepted", "coords", "used", "counter")
    }
    self_proof = ev(6, 40, 60, 8)  # GDRA satisfying the external-proof coordinate itself
    assert 6 not in run(kernel, [*CAMPAIGN, self_proof])["accepted"]
    imported = ev(7, 40, 70, 8, effect="proof_issue", imported=True)
    assert 7 in run(kernel, [*CAMPAIGN, imported])["accepted"]


def test_budget_conserved(kernel: KernelProcess) -> None:
    v = run(kernel, CAMPAIGN)
    assert v["used"] == [4, 2]  # additive: 1+1+1+1; peak: max(2,2,2,2)
    over = run(kernel, [*CAMPAIGN, ev(8, 40, 80, 3, debit=[7, 1])])
    assert 8 not in over["accepted"]
    assert over["used"] == [4, 2]


@pytest.mark.requirement("GM-GDR-027")
def test_t_gdr_027(kernel: KernelProcess) -> None:
    with_counter = [ev(1, 0, 10, 3, counter=[501]), ev(2, 10, 20, 4, counter=[501])]
    dropped = ev(3, 20, 30, 5, counter=[], closure=True)
    v = run(kernel, [*with_counter, dropped])
    assert v["accepted"] == [1, 2]
    assert v["counter"] == [501]
    assert v["closed"] is False
    kept = ev(3, 20, 30, 5, counter=[501], closure=True)
    v = run(kernel, [*with_counter, kept])
    assert v["closed"] is True
    assert v["counter"] == [501]
    assert 4 not in run(kernel, [*with_counter, kept, ev(4, 30, 40, 6, counter=[501])])["accepted"]


@pytest.mark.requirement("GM-GDR-023")
def test_t_gdr_023(kernel: KernelProcess) -> None:
    kinds = [
        {"kind": "Partial", "receipt": 1, "residue": 2},
        {"kind": "Unsupported", "fragment": 3},
        {"kind": "Exhausted", "bound": 4, "open_region": 5},
        {"kind": "Quarantined", "reason": 6},
        {"kind": "Failed", "class": "descent", "predicate": 7},
    ]
    for d in kinds:
        v = run(kernel, [ev(1, 0, 10, 3, d)])
        assert v["coords"][0]["disp"] == d["kind"]
        assert v["canonical"][0][4] != 2  # the wire tag of the disposition is never the success tag


def test_problem9_theorems_audited() -> None:
    audit = json.loads((PROJECT / "out" / "software" / "axiom-audit.json").read_text(encoding="utf-8"))
    thms = {t["name"]: t for t in audit["theorems"] if t["kind"] == "theorem"}
    for n in (
        "Event.dec_enc",
        "Event.enc_injective",
        "inv_deliver",
        "inv_run",
        "run_purge",
        "run_no_forbidden",
        "run_conserves",
        "deliver_used_monotone",
        "run_redelivery",
        "stale_refused",
        "omission_refused",
        "accepted_retains",
        "Disp.dec_enc",
        "adapter_success_iff",
        "ready_conjunctive",
    ):
        t = thms[f"GaiMua.Gdra.{n}"]
        assert set(t["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}, n
    assert audit["findings"] == []
