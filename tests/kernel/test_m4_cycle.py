"""Chapter 73 on the engine's own runs: the R-6 turn is judged by the discovery cycle (`dcy_*`), and the refusals of
§73.11 are the kernel's.

The R-6 turn opens from the certified language gap, follows `SM-GMUS-RISING-SEA` to `COMPUTED`, keeps one budget,
reports its disposition as an operational state, and closes with the original obstruction resolved with evidence.
The closure of round 2 names a benchmark (the preregistered ladder), a scope and evidence. The successor (the
extended world) is admitted by a route independent of the forge, with fresh identity and nothing inherited.
"""

from __future__ import annotations

from collections.abc import Iterator
from typing import Any

import pytest

from gaimua.kernel_client import KernelConfig, KernelProcess

pytestmark = pytest.mark.lean

PATH = [
    "OBSTRUCTION_REGISTERED", "EXTENSION_PROPOSED", "WORLD_SPECIFIED", "PROBE_PLANNED", "RECEIVED", "ROUTED",
    "LOCALIZED", "REALIZATION_PLANNED", "EXECUTED", "COHERENCE_CHECKED", "COMPUTED",
]  # fmt: skip
TURN: dict[str, Any] = {
    "judgment": "dcy_turn",
    "input": {"kind": "obstruction", "ref": "language-gap e565aa00 (R-6)"},
    "path": PATH,
    "plans": [{"version": "R-6/v1", "budget": 40}],
    "disposition": "COMPUTED",
    "reported_as": "COMPUTED",
    "residual_refs": [],
    "non_equivalence_refs": [],
    "original_obstruction_status": {"status": "resolved", "evidence": ["checkB accepted on A2+add*c1"]},
}
GEN = {"id": "A2", "digest": "d-A2", "route": "forge", "methods": ["language up to 2 cups"], "identity": ["a"] * 9}
CHILD = {"id": "A2+add*c1", "digest": "d-ext", "route": "corr_world", "methods": [],
         "identity": [f"fresh-{i}" for i in range(9)]}  # fmt: skip


@pytest.fixture(scope="module")
def k() -> Iterator[KernelProcess]:
    cfg = KernelConfig()
    if not cfg.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(cfg) as kp:
        yield kp


def judge(k: KernelProcess, p: dict[str, Any]) -> dict[str, Any]:
    return k.call("judge", p).result["outcome"]


@pytest.mark.requirement("GM-RMD-003", "GM-RMD-005", "GM-RMD-006", "GM-RMD-009", "GM-RMD-010")
def test_the_r6_turn_keeps_the_discipline(k: KernelProcess) -> None:
    assert judge(k, TURN)["value"]["class"] == "turn-accepted"


@pytest.mark.requirement("GM-RMD-003", "GM-RMD-005", "GM-RMD-006", "GM-RMD-007", "GM-RMD-009", "GM-RMD-010")
@pytest.mark.parametrize(
    ("change", "code"),
    [
        ({"input": {"kind": "novelty"}}, "F-DCY-SIGNAL-OPENED"),
        ({"path": ["EXECUTED", "COMPUTED"]}, "F-DCY-DISPOSITION-EARLY"),
        ({"path": [*PATH[:-1], "PARTIAL", "TRANSPORT_EVALUATED"]}, "F-DCY-NONCOMPUTED-ADVANCED"),
        ({"plans": [{"version": "R-6/v1", "budget": 40}, {"version": "R-6/v1", "budget": 80}]}, "F-DCY-BUDGET-GROWN"),
        ({"reported_as": "proved"}, "F-DCY-DISPOSITION-AS-STATUS"),
        ({"disposition": "PARTIAL", "path": [*PATH[:-1], "PARTIAL"]}, "F-DCY-FAILURE-DISCARDED"),
        ({"original_obstruction_status": {"status": "unstatable"}}, "F-DCY-QUESTION-CHANGED"),
        (
            {"non_equivalences": [{"disposition": "INVERSE_UNAVAILABLE", "inferred": "no-inverse"}]},
            "F-DCY-INVERSE-DENIED",
        ),
    ],
)
def test_the_turn_refusals(k: KernelProcess, change: dict[str, Any], code: str) -> None:
    assert judge(k, {**TURN, **change})["code"] == code


@pytest.mark.requirement("GM-RMD-013", "GM-RMD-014", "GM-RMD-017")
def test_the_closure_of_round_2(k: KernelProcess) -> None:
    c = {
        "judgment": "dcy_closure",
        "frontier": ["R-6"],
        "terminals": {"R-6": "scoped construction (Lambda algebraic on A2 under Algebraicity)"},
        "representation": [
            "handoffs",
            "checker_results",
            "abstentions",
            "omissions",
            "losses",
            "taints",
            "open_obligations",
        ],
        "reported_as_result": False,
        "gain_judgment": {
            "benchmark": "ladder round 2, digest 0c696324",
            "scope": "A2, language up to 2 cups",
            "evidence": "R-6.json",
        },
        "conclusion_grounds": ["kernel-receipt"],
    }
    assert judge(k, c)["value"]["class"] == "closure-accepted"
    assert judge(k, {**c, "conclusion_grounds": ["novelty"]})["code"] == "F-DCY-CLOSURE-AS-RESULT"
    assert judge(k, {**c, "gain_judgment": {"benchmark": ""}})["code"] == "F-DCY-GAIN-UNBENCHMARKED"
    assert judge(k, {**c, "frontier": ["R-6", "R-7"]})["code"] == "F-DCY-CLOSURE-INCOMPLETE"


@pytest.mark.requirement("GM-RMD-012", "GM-RMD-015", "GM-RMD-016")
def test_the_succession_to_the_extended_world(k: KernelProcess) -> None:
    s = {"judgment": "dcy_succession", "before": GEN, "after": GEN, "successor_methods": ["pull theta along m"],
         "difference": "", "admitted": True, "child": CHILD, "inherited": []}  # fmt: skip
    assert judge(k, s)["value"]["class"] == "succession-accepted"
    assert judge(k, {**s, "child": {**CHILD, "route": "forge"}})["code"] == "F-DCY-INHERITED-AUTHORITY"
    assert judge(k, {**s, "successor_methods": GEN["methods"]})["code"] == "F-DCY-RELABELLED-REPEAT"
    assert judge(k, {**s, "after": {**GEN, "digest": "changed"}})["code"] == "F-DCY-PREDECESSOR-MUTATED"
    assert judge(k, {**s, "running_actions": ["relax-checker"]})["code"] == "F-DCY-SELF-REWRITE"


@pytest.mark.requirement("GM-RMD-004", "GM-RMD-008", "GM-RMD-105")
def test_roles_principals_and_negative_facts(k: KernelProcess) -> None:
    assert judge(k, {"judgment": "dcy_role", "role": "GCA", "action": "execute-own-cover"})["code"] == (
        "F-DCY-PROPOSER-EXECUTED"
    )
    assert (
        judge(k, {"judgment": "dcy_role", "role": "GMUS", "action": "propose-world"})["value"]["class"] == "permitted"
    )
    p = {"judgment": "dcy_principals", "proposer": "forge", "executor": "kernel", "certifier": "kernel",
         "promoter": "gate", "publisher": "author"}  # fmt: skip
    assert judge(k, p)["value"]["class"] == "separated"
    assert judge(k, {**p, "certifier": "forge"})["code"] == "F-DCY-PROPOSER-EXECUTED"
    for fact, code in [("transport-equivalence", "F-ENG-TRANSPORT-AS-EQUIVALENCE"),
                       ("eligibility-promotes", "F-PRO-ELIGIBILITY-AS-AUTHORIZATION")]:  # fmt: skip
        assert judge(k, {"judgment": "dcy_negative_fact", "fact": fact})["code"] == code
