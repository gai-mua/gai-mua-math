"""M3-7, Chapter 55 (T-CYC-001 to T-CYC-021): the coupled rising-sea cycle.

Every route is judged by ring R1 (`GaiMua.Language.Cycle`). The fixture is the worked example of §55.10: one turn of
the cycle, from a forward export through a deficit judged as expressivity pressure to a bounded world probe.
"""

from __future__ import annotations

import copy
from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean

RANK = {
    "world_producer": 0,
    "language_producer": 0,
    "producer": 0,
    "coordination_detector": 0,
    "boundary_validator": 1,
    "semantic_validator": 1,
    "proof_receipt_issuer": 1,
    "freeze_requester": 1,
    "use_activation": 2,
    "status_authority": 2,
    "freeze_authoriser": 2,
    "publication_authority": 3,
    "freeze_executor": 3,
}
EDGES = [{"src": "world_producer", "tgt": "boundary_validator"}, {"src": "boundary_validator", "tgt": "use_activation"}]


def envelope(eid: str, direction: str, **kw: Any) -> dict[str, Any]:
    world, language = {"world": "W0"}, {"language": "L1"}
    producer, consumer = (world, language) if direction == "WorldToLanguage" else (language, world)
    e = {
        "id": eid,
        "direction": direction,
        "producer": producer,
        "consumer": consumer,
        "epochs_fresh": True,
        "closure": "closure:1",
        "idempotency": f"key:{eid}",
        "manifest": "manifest:1",
    }
    e.update(kw)
    return e


FWD, RET = envelope("t1", "WorldToLanguage"), envelope("t2", "LanguageToWorld")
JUDGMENT = {
    "class": "ExpressivityPressure",
    "evidence": ["attempt:1", "null:2"],
    "excluded": ["validator_outage"],
    "confounders": ["sampling"],
    "effect": "question",
    "reviewer_principal": "principal:R",
    "proposer_principal": "principal:P",
}
CHAIN: dict[str, Any] = {
    "deficit": {"id": "deficit:1", "judgment": JUDGMENT},
    "return_envelope": RET,
    "disposition": {"for": "t2", "state": "eligible", "fresh": True},
    "feedback": "deficit:1",
    "target": "T",
    "current_target": "T",
}
CAMPAIGN: dict[str, Any] = {
    "question": "q:object-vs-map",
    "stages": ["export", "compile", "report", "return", "probe", "successor"],
    "open_descendants": [],
    "forward_closure": True,
    "replay_address": "sha256:ab",
    "exit": "exit:1",
    "premises": [{"from": "exit:1", "to": "probe:1"}, {"from": "probe:1", "to": "deficit:1"}],
}


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


@pytest.mark.requirement("GM-GML-120")
def test_t_cyc_001(kernel: KernelProcess) -> None:
    ok(kernel.judge("cyc_rank", rank=RANK, edges=EDGES))
    cyclic = [*EDGES, {"src": "use_activation", "tgt": "world_producer"}]
    refused(kernel.judge("cyc_rank", rank=RANK, edges=cyclic), "F-CYC-AUTHORITY-CYCLE")
    refused(kernel.judge("cyc_rank", rank=RANK | {"freeze_executor": 1}, edges=EDGES), "F-CYC-AUTHORITY-CYCLE")
    refused(kernel.judge("cyc_rank", rank={}, edges=EDGES), "F-CYC-AUTHORITY-CYCLE")


@pytest.mark.requirement("GM-GML-121")
def test_t_cyc_002(kernel: KernelProcess) -> None:
    edge = {"edges": EDGES, "role": "boundary_validator", "subject": "use_activation"}
    ok(kernel.judge("cyc_authority", basis="declared_edge", **edge))
    for basis in (
        "producer_agreement",
        "repeated_confirmation",
        "majority_vote",
        "benchmark_success",
        "cycle_stability",
    ):
        refused(kernel.judge("cyc_authority", basis=basis, **edge), "F-CYC-AGGREGATED-AUTHORITY")
    r = refused(
        kernel.judge(
            "cyc_authority", edges=EDGES, role="world_producer", subject="use_activation", basis="declared_edge"
        ),
        "F-CYC-AGGREGATED-AUTHORITY",
    )
    assert "world_producer to use_activation" in r.detail


@pytest.mark.requirement("GM-GML-122")
def test_t_cyc_003(kernel: KernelProcess) -> None:
    fields = [
        "world_snapshot",
        "language_snapshot",
        "objective",
        "protected_residuals",
        "budget",
        "admitted_treaties",
        "authority_assignments",
        "rank_function",
        "semantic_projection",
        "budget_projection",
        "stop_conditions",
    ]
    ok(kernel.judge("cyc_manifest", frozen_at=1, first_transfer=2, fields=fields))
    refused(
        kernel.judge("cyc_manifest", frozen_at=1, first_transfer=2, fields=fields, amended=["stop_conditions"]),
        "F-CYC-MANIFEST-UNFROZEN",
    )
    refused(kernel.judge("cyc_manifest", frozen_at=3, first_transfer=2, fields=fields), "F-CYC-MANIFEST-UNFROZEN")
    refused(kernel.judge("cyc_manifest", frozen_at=1, first_transfer=2, fields=fields[:-1]), "F-CYC-MANIFEST-UNFROZEN")


@pytest.mark.requirement("GM-GML-123")
def test_t_cyc_004(kernel: KernelProcess) -> None:
    assert ok(kernel.judge("cyc_consume", expected="language", subject={"language": "L1"}))["ref"] == "L1"
    refused(kernel.judge("cyc_consume", expected="language", subject={"world": "W0"}), "F-CYC-SUBJECT-KIND")
    ok(kernel.judge("cyc_envelope", envelope=FWD, disposition_concerns="transfer_eligibility"))
    swapped = FWD | {"producer": {"language": "L1"}, "consumer": {"world": "W0"}}
    refused(
        kernel.judge("cyc_envelope", envelope=swapped, disposition_concerns="transfer_eligibility"),
        "F-CYC-SUBJECT-KIND",
    )
    refused(kernel.judge("cyc_envelope", envelope=FWD, disposition_concerns="semantic_adequacy"), "F-CYC-SUBJECT-KIND")


@pytest.mark.requirement("GM-GML-124")
def test_t_cyc_005(kernel: KernelProcess) -> None:
    ok(kernel.judge("cyc_evidence", envelope=FWD))
    refused(kernel.judge("cyc_evidence", envelope=FWD | {"epochs_fresh": False}), "F-CYC-STALE-FAILS-OPEN")
    refused(kernel.judge("cyc_evidence", envelope=FWD | {"closure": ""}), "F-CYC-STALE-FAILS-OPEN")
    refused(
        kernel.judge(
            "cyc_evidence", envelope=FWD, omitted_producer_fields=["assumption"], consumer_filled=["assumption"]
        ),
        "F-CYC-CONSUMER-REPAIR",
    )


@pytest.mark.requirement("GM-GML-125")
def test_t_cyc_006(kernel: KernelProcess) -> None:
    ok(kernel.judge("cyc_return", forward=FWD, disposition_for="t2", **{"return": RET}))
    refused(kernel.judge("cyc_return", forward=FWD, disposition_for="t1", **{"return": RET}), "F-CYC-RETURN-UNJUDGED")
    refused(kernel.judge("cyc_return", forward=FWD, disposition_for="t1", **{"return": FWD}), "F-CYC-RETURN-UNJUDGED")
    for effect in ("activate", "prove", "promote", "publish", "mutate_world"):
        refused(kernel.judge("cyc_complete", effect=effect), "F-CYC-TRANSFER-ACTIVATES")
    ok(kernel.judge("cyc_complete", effect="record_completion"))


@pytest.mark.requirement("GM-GML-126")
def test_t_cyc_007(kernel: KernelProcess) -> None:
    ok(kernel.judge("cyc_resolve", registry=["W0"], subject={"world": "W0"}, basis="own_registry"))
    refused(
        kernel.judge("cyc_resolve", registry=["W0"], subject={"world": "W0"}, basis="transfer_succeeded"),
        "F-CYC-SELF-RESOLVING",
    )
    refused(
        kernel.judge("cyc_resolve", registry=[], subject={"world": "W9"}, basis="own_registry"), "F-CYC-SELF-RESOLVING"
    )


@pytest.mark.requirement("GM-GML-127")
def test_t_cyc_008(kernel: KernelProcess) -> None:
    ok(kernel.judge("cyc_validator", source="external_authority_context", grant=True))
    refused(kernel.judge("cyc_validator", source="transfer_payload", grant=True), "F-CYC-VALIDATOR-NOMINATED")
    refused(
        kernel.judge("cyc_validator", source="external_authority_context", grant=False), "F-CYC-VALIDATOR-NOMINATED"
    )


@pytest.mark.requirement("GM-GML-128")
def test_t_cyc_009(kernel: KernelProcess) -> None:
    for claim in ("admissible", "adequate", "status"):
        refused(kernel.judge("cyc_agreement", basis="other_system_accepted", claim=claim), "F-CYC-MUTUAL-APPROVAL")
    ok(kernel.judge("cyc_agreement", basis="independent_validation", claim="adequate"))


@pytest.mark.requirement("GM-GML-129")
def test_t_cyc_010(kernel: KernelProcess) -> None:
    three = ["information", "preservation", "loss"]
    ok(kernel.judge("cyc_profiles", profiles=three, composed_by=["union", "intersection", "cumulative"]))
    refused(kernel.judge("cyc_profiles", profiles=["combined"], composed_by=["union"]), "F-CYC-PROFILES-MERGED")
    refused(
        kernel.judge("cyc_profiles", profiles=three, composed_by=["union", "union", "union"]), "F-CYC-PROFILES-MERGED"
    )


@pytest.mark.requirement("GM-GML-130")
def test_t_cyc_011(kernel: KernelProcess) -> None:
    ok(kernel.judge("cyc_stage", from_stage="elaboration", for_stage="elaboration"))
    refused(kernel.judge("cyc_stage", from_stage="elaboration", for_stage="canonicalisation"), "F-CYC-STAGE-CARRIED")


@pytest.mark.requirement("GM-GML-131")
def test_t_cyc_012(kernel: KernelProcess) -> None:
    ok(kernel.judge("cyc_fragment", accepted=True, activates=False))
    refused(kernel.judge("cyc_fragment", accepted=True, activates=True), "F-CYC-ACCEPTANCE-AS-ACTIVATION")


@pytest.mark.requirement("GM-GML-132")
def test_t_cyc_013(kernel: KernelProcess) -> None:
    ok(kernel.judge("cyc_causal", causal=JUDGMENT))
    same = JUDGMENT | {"reviewer_principal": "principal:P"}  # another service name, one controlling principal
    refused(kernel.judge("cyc_causal", causal=same), "F-CYC-SELF-CAUSAL")
    refused(kernel.judge("cyc_causal", causal=JUDGMENT | {"evidence": []}), "F-CYC-SELF-CAUSAL")


@pytest.mark.requirement("GM-GML-133")
def test_t_cyc_014(kernel: KernelProcess) -> None:
    outage = JUDGMENT | {"class": "OperationalFailure", "effect": "world_inadequate"}
    refused(kernel.judge("cyc_causal", causal=outage), "F-CYC-OUTAGE-AS-MATHEMATICS")
    ok(kernel.judge("cyc_causal", causal=outage | {"effect": "none"}))
    ok(kernel.judge("cyc_causal", causal=outage, independent_evidence=True))
    ind = JUDGMENT | {"class": "Indeterminate"}
    refused(kernel.judge("cyc_causal", causal=ind, overridden_by="proposal:7"), "F-CYC-INDETERMINATE-OVERRIDDEN")


@pytest.mark.requirement("GM-GML-134")
def test_t_cyc_015(kernel: KernelProcess) -> None:
    ok(kernel.judge("cyc_probe", **CHAIN))
    for drop in ("return_envelope", "disposition", "feedback"):
        c = copy.deepcopy(CHAIN)
        del c[drop]
        refused(kernel.judge("cyc_probe", **c), "F-CYC-PROBE-UNTHREADED")
    refused(
        kernel.judge("cyc_probe", **CHAIN | {"disposition": {"for": "t1", "state": "eligible", "fresh": True}}),
        "F-CYC-PROBE-UNTHREADED",
    )  # the forward disposition
    refused(
        kernel.judge("cyc_probe", **CHAIN | {"disposition": {"for": "t2", "state": "eligible", "fresh": False}}),
        "F-CYC-PROBE-UNTHREADED",
    )  # stale
    refused(kernel.judge("cyc_probe", **CHAIN | {"current_target": "T'"}), "F-CYC-PROBE-UNTHREADED")
    other = {"id": "deficit:1", "judgment": JUDGMENT | {"class": "LanguageDesignDefect"}}
    refused(kernel.judge("cyc_probe", **CHAIN | {"deficit": other}), "F-CYC-PROBE-UNTHREADED")


@pytest.mark.requirement("GM-GML-135")
def test_t_cyc_016(kernel: KernelProcess) -> None:
    recs = [
        {"kind": "request", "actor": "a"},
        {"kind": "authorisation", "actor": "b"},
        {"kind": "execution", "actor": "c"},
        {"kind": "detector", "actor": "d"},
    ]
    ok(kernel.judge("cyc_freeze", records=recs))
    refused(
        kernel.judge("cyc_freeze", records=[{"kind": "detector", "actor": "d"}, {"kind": "execution", "actor": "d"}]),
        "F-CYC-DETECTOR-FREEZES",
    )
    refused(
        kernel.judge("cyc_freeze", records=[*recs[:3], {"kind": "detector", "actor": "c"}]), "F-CYC-DETECTOR-FREEZES"
    )


@pytest.mark.requirement("GM-GML-136")
def test_t_cyc_017(kernel: KernelProcess) -> None:
    f = ["trigger", "subject", "branch", "authority_identity", "capability"]
    ok(kernel.judge("cyc_intervene", fields=f, effect_kind="freeze", prohibited=["status_change"], via_carrier=True))
    refused(
        kernel.judge("cyc_intervene", fields=f, effect_kind="freeze", prohibited=["status_change"]),
        "F-CYC-EFFECT-OUTSIDE-CARRIER",
    )
    refused(
        kernel.judge("cyc_intervene", fields=f, effect_kind="promote", prohibited=["x"], via_carrier=True),
        "F-CYC-EFFECT-OUTSIDE-CARRIER",
    )


@pytest.mark.requirement("GM-GML-137")
def test_t_cyc_018(kernel: KernelProcess) -> None:
    t = {"statement": "∀ n, ∃ m, n < m", "binders": ["n : ℕ"], "quantifiers": ["∀", "∃"], "assumptions": []}
    a = ok(kernel.judge("cyc_target", **t))["target_id"]
    b = ok(kernel.judge("cyc_target", **t | {"assumptions": ["n > 0"]}))["target_id"]
    assert a != b
    assert a == ok(kernel.judge("cyc_target", **t))["target_id"]
    ok(kernel.judge("cyc_approve", reviewed=a, applied=a))
    refused(kernel.judge("cyc_approve", reviewed=a, applied=b), "F-CYC-TARGET-ALTERED")


@pytest.mark.requirement("GM-GML-138")
def test_t_cyc_019(kernel: KernelProcess) -> None:
    f = ["rationale", "compensating_controls", "affected_artifacts", "duration", "authority", "worst_case"]
    ok(kernel.judge("cyc_waive", rule="retention_window", fields=f))
    refused(kernel.judge("cyc_waive", rule="proof_obligation", fields=f), "F-CYC-WAIVER-MATHEMATICAL")
    refused(kernel.judge("cyc_waive", rule="authority_assignment", fields=f), "F-CYC-WAIVER-MATHEMATICAL")
    refused(kernel.judge("cyc_waive", rule="retention_window", fields=f[:3]), "F-CYC-WAIVER-MATHEMATICAL")


@pytest.mark.requirement("GM-GML-139")
def test_t_cyc_020(kernel: KernelProcess) -> None:
    ok(kernel.judge("cyc_exit", campaign=CAMPAIGN))
    refused(kernel.judge("cyc_exit", campaign=CAMPAIGN | {"replay_address": ""}), "F-CYC-CIRCULAR-EXIT")


@pytest.mark.requirement("GM-GML-140")
def test_t_cyc_021(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("cyc_exit", campaign=CAMPAIGN | {"open_descendants": ["validation:3"]}), "F-CYC-EXIT-WITH-OPEN"
    )
    refused(kernel.judge("cyc_exit", campaign=CAMPAIGN | {"forward_closure": False}), "F-CYC-EXIT-WITH-OPEN")
    circular = [*CAMPAIGN["premises"], {"from": "deficit:1", "to": "declaration_of_closure"}]
    refused(kernel.judge("cyc_exit", campaign=CAMPAIGN | {"premises": circular}), "F-CYC-CIRCULAR-EXIT")


@pytest.mark.requirement("GM-GML-125", "GM-GML-129", "GM-GML-135", "GM-GML-136")
def test_each_check_isolated(kernel: KernelProcess) -> None:
    r = refused(
        kernel.judge("cyc_return", forward=RET, disposition_for="t1", **{"return": FWD}), "F-CYC-RETURN-UNJUDGED"
    )
    assert r.field == "direction"
    r = refused(
        kernel.judge(
            "cyc_profiles", profiles=["information", "loss"], composed_by=["union", "intersection", "cumulative"]
        ),
        "F-CYC-PROFILES-MERGED",
    )
    assert r.field == "profiles"
    recs = [
        {"kind": "request", "actor": "a"},
        {"kind": "authorisation", "actor": "b"},
        {"kind": "execution", "actor": ""},
    ]
    r = refused(kernel.judge("cyc_freeze", records=recs), "F-CYC-DETECTOR-FREEZES")
    assert r.field == "records"
    f = ["trigger", "subject", "branch", "authority_identity"]
    r = refused(
        kernel.judge("cyc_intervene", fields=f, effect_kind="freeze", prohibited=["x"], via_carrier=True),
        "F-CYC-EFFECT-OUTSIDE-CARRIER",
    )
    assert r.field == "fields"
