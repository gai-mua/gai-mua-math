"""M3-2, Chapter 43: TRE, the twin engine (T-TRE-001 to T-TRE-008).

The campaign of §43.8 is run with real kernel steps: the descent obstruction of step 1 and the computation of step 5
are calls to the obstruction head (L5) of the kernel, and the ledger records for each the layer called and the
conformance hash of the kernel that answered (`GaiMua.Universe.Twin.checkSteps`).
"""

from __future__ import annotations

from typing import Any

import pytest
from test_m2_obstruction import TRIANGLE, datum

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


@pytest.mark.requirement("GM-TRE-008")
def test_t_tre_001(kernel: KernelProcess) -> None:
    refused(kernel.judge("tre_authorize", half="TNCA", capability="admit-world"), "F-TRE-ENGINE-ADMITS")
    refused(kernel.judge("tre_authorize", half="TNRA", capability="write-status"), "F-TRE-ENGINE-ADMITS")
    ok(kernel.judge("tre_authorize", half="TNCA", capability="propose-world"))
    ok(kernel.judge("tre_authorize", half="TNRA", capability="execute"))
    refused(kernel.judge("tre_authorize", half="TNCA", capability="execute"), "F-TRE-HALVES-MERGED")
    refused(kernel.judge("tre_authorize", half="TNRA", capability="propose-world"), "F-TRE-HALVES-MERGED")


LEDGER = {
    "tasks": ["A", "B", "C"],
    "outcomes": [
        {"task": "A", "outcome": "Success"},
        {"task": "B", "outcome": "Unknown"},
        {"task": "C", "outcome": "Success"},
    ],
    "obstructions": ["obstruction:A"],
    "proposals": ["candidate:W'"],
    "authority_effect": "None",
}


@pytest.mark.requirement("GM-TRE-009")
def test_t_tre_002(kernel: KernelProcess) -> None:
    ok(kernel.judge("tre_ledger", ledger=LEDGER))
    without_b = {**LEDGER, "outcomes": [o for o in LEDGER["outcomes"] if o["task"] != "B"]}
    refused(kernel.judge("tre_ledger", ledger=without_b), "F-TRE-LEDGER-INCOMPLETE")
    refused(kernel.judge("tre_ledger", ledger={**LEDGER, "authority_effect": "Admit"}), "F-TRE-CAMPAIGN-CONCLUDES")
    refused(kernel.judge("tre_conclude", basis="completion"), "F-TRE-CAMPAIGN-CONCLUDES")
    ok(kernel.judge("tre_conclude", basis="receipt", receipt="receipt:task-C"))


@pytest.mark.requirement("GM-TRE-010")
def test_t_tre_003(kernel: KernelProcess) -> None:
    data_cycle = [
        {"src": "TNRA", "tgt": "TNCA", "kind": "data"},
        {"src": "TNCA", "tgt": "TNRA", "kind": "data"},
        {"src": "TNCA", "tgt": "admission-authority", "kind": "authority"},
    ]
    v = ok(kernel.judge("tre_authority", edges=data_cycle))
    assert v["acyclic_authority"] is True
    authority_cycle = [*data_cycle, {"src": "admission-authority", "tgt": "TNCA", "kind": "authority"}]
    refused(kernel.judge("tre_authority", edges=authority_cycle), "F-TRE-AUTHORITY-CYCLE")
    # a forged rank certificate is checked, not trusted
    refused(
        kernel.judge(
            "tre_authority",
            edges=authority_cycle,
            rank=[{"node": "TNCA", "rank": 0}, {"node": "admission-authority", "rank": 0}],
        ),
        "F-TRE-AUTHORITY-CYCLE",
    )
    refused(kernel.judge("tre_validate", by_admission=True), "F-TRE-OBSTRUCTION-VALIDATED")


@pytest.mark.requirement("GM-TRE-011")
def test_t_tre_004(kernel: KernelProcess) -> None:
    for b in ("halves-agree", "multiple-routes", "resolution"):
        refused(kernel.judge("tre_conclude", basis=b), "F-TRE-ORCHESTRATION-AUTHORITY")


@pytest.mark.requirement("GM-TRE-045")
def test_t_tre_005(kernel: KernelProcess) -> None:
    w = {"id": "W", "version": "1"}
    ok(kernel.judge("tre_execution", compiled=w, steps=[w, w], reported=w))
    swapped = {"id": "W'", "version": "1"}
    refused(kernel.judge("tre_execution", compiled=w, steps=[w, swapped], reported=w), "F-TRE-WORLD-CHANGED-MIDRUN")
    refused(kernel.judge("tre_execution", compiled=w, steps=[w], reported=swapped), "F-TRE-WORLD-CHANGED-MIDRUN")


@pytest.mark.requirement("GM-TRE-046")
def test_t_tre_006(kernel: KernelProcess) -> None:
    no_site = {"descent": False}
    refused(
        kernel.judge("tre_decompose", supplied=no_site, label="cover", context=[0, 1], parts=[[0], [1]]),
        "F-TRE-PARTITION-AS-COVER",
    )
    assert (
        ok(kernel.judge("tre_decompose", supplied=no_site, label="partition", context=[0, 1], parts=[[0], [1]]))[
            "recorded_as"
        ]
        == "partition"
    )
    site = {"contexts": [[], [0], [1], [0, 1]], "descent": False}
    assert (
        ok(kernel.judge("tre_decompose", supplied=site, label="cover", context=[0, 1], parts=[[0], [1]]))["recorded_as"]
        == "cover"
    )
    # L0 decides: the parts do not cover the context
    refused(
        kernel.judge("tre_decompose", supplied=site, label="cover", context=[0, 1], parts=[[0]]),
        "F-TRE-PARTITION-AS-COVER",
    )
    refused(
        kernel.judge("tre_decompose", supplied=site, label="descent", context=[0, 1], parts=[[0], [1]]),
        "F-TRE-PARTITION-AS-COVER",
    )


def events() -> list[dict[str, Any]]:
    return [
        {"kind": "spend", "amount": 3},
        {"kind": "outcome", "task": "A", "outcome": "Success"},
        {"kind": "obstruction", "ref": "obstruction:A"},
        {"kind": "outcome", "task": "B", "outcome": "Unknown"},
        {"kind": "proposal", "ref": "candidate:W'"},
        {"kind": "evidence", "ref": "receipt:1", "class": "computed"},
        {"kind": "outcome", "task": "C", "outcome": "Success"},
    ]


@pytest.mark.requirement("GM-TRE-047")
def test_t_tre_007(kernel: KernelProcess) -> None:
    state = ok(kernel.judge("tre_run", target="q", tasks=["A", "B", "C"], events=events()))
    assert state["consumed"] == 3
    assert [o["task"] for o in state["outcomes"]] == ["A", "B", "C"]
    ok(kernel.judge("tre_run", target="q", tasks=["A", "B", "C"], events=events(), recorded=state))
    refused(
        kernel.judge("tre_run", target="q", tasks=["A", "B", "C"], events=events(), recorded={**state, "consumed": 2}),
        "F-TRE-RUNTIME-WRITES-STATUS",
    )
    refused(
        kernel.judge(
            "tre_run",
            target="q",
            tasks=["A", "B", "C"],
            events=[*events(), {"kind": "write-status", "status": "proved"}],
        ),
        "F-TRE-RUNTIME-WRITES-STATUS",
    )


@pytest.mark.requirement("GM-TRE-051")
def test_t_tre_008(kernel: KernelProcess) -> None:
    # step 1: the descent obstruction over the triangle cover, by the obstruction head of the kernel (L5)
    common = {"thresholds": [[1, 10], [1, 2]], "left_threshold": 1}
    r1 = kernel.call("judge", {"judgment": "obstruction_head", "nerve": TRIANGLE, "datum": datum((1, 1, 1)), **common})
    assert isinstance(r1.outcome, outcome.Success), r1.outcome
    # step 5: the same computation on a datum that glues (a coboundary)
    r5 = kernel.call("judge", {"judgment": "obstruction_head", "nerve": TRIANGLE, "datum": datum((1, -1, 0)), **common})
    assert isinstance(r5.outcome, outcome.Success), r5.outcome
    steps = [{"op": "obstruction", "layer": "L5", "conformance_hash": r.consistency_hash} for r in (r1, r5)]
    ok(kernel.judge("tre_steps", steps=steps))
    refused(kernel.judge("tre_steps", steps=[{"op": "obstruction"}, steps[1]]), "F-TRE-KERNEL-STEP-UNRECORDED")
    refused(
        kernel.judge("tre_steps", steps=[{**steps[0], "conformance_hash": "0" * 64}]), "F-TRE-KERNEL-STEP-UNRECORDED"
    )
    refused(kernel.judge("tre_steps", steps=[{**steps[0], "layer": "L0"}]), "F-TRE-KERNEL-STEP-UNRECORDED")
