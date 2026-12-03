"""Chapters 4-8 and 21-26: governance machines, the governed state, the chain of non-implications, epochs and
succession, the Chapter 7 records, citations, provenance, antecedence, migrations; the waist and the families."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

import pytest
from builders import binding, h

from gaimua import outcome
from gaimua.api.waist import WAIST, WaistRefusal, require_note
from gaimua.failures import UnregisteredFailure, family_of
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean
PROJECT = Path(__file__).resolve().parents[2]


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> None:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o


# --------------------------------------------------------------------------------------------- Chapter 4
@pytest.mark.requirement("GM-PRM-021")
def test_t_sts_012(kernel: KernelProcess) -> None:
    path = [
        "REQUEST_RECORDED",
        "REQUEST_TYPE_CHECKED",
        "DOSSIER_ASSEMBLED",
        "ELIGIBILITY_CHECKED",
        "ELIGIBLE",
        "AUTHORIZED",
    ]
    ok(kernel.judge("status_history", states=path))
    refused(kernel.judge("status_history", states=["REQUEST_RECORDED", "AUTHORIZED"]), "F-SLF-FLOW-SHORTCUT")
    refused(kernel.judge("status_history", states=[*path[:4], "AUTHORIZED"]), "F-SLF-FLOW-SHORTCUT")


@pytest.mark.requirement("GM-PRM-022", "GM-PRM-023")
def test_t_sts_013_014(kernel: KernelProcess) -> None:
    assert ok(kernel.judge("eligibility", assessable=False, eligible=True)) == "UNDETERMINED"
    assert ok(kernel.judge("eligibility", assessable=True, eligible=False)) == "INELIGIBLE"
    path = [
        "REQUEST_RECORDED",
        "REQUEST_TYPE_CHECKED",
        "DOSSIER_ASSEMBLED",
        "ELIGIBILITY_CHECKED",
        "ELIGIBLE",
        "NARROWED",
    ]
    ok(kernel.judge("status_history", states=path))


@pytest.mark.requirement("GM-PRM-024", "GM-PRM-025", "GM-PRM-020")
def test_t_sts_015_016_t_pln_011(kernel: KernelProcess) -> None:
    m = h("manifest")
    ok(kernel.judge("publish", manifest_sealed=True, sealed_digest=m, authorised_digest=m, published_digest=m))
    refused(
        kernel.judge("publish", manifest_sealed=False, sealed_digest=m, authorised_digest=m, published_digest=m),
        "F-PRM-PROMOTION-AS-PUBLICATION",
    )
    refused(
        kernel.judge("publish", manifest_sealed=True, sealed_digest=m, authorised_digest=h("x"), published_digest=m),
        "F-PRM-PROMOTION-AS-PUBLICATION",
    )
    refused(
        kernel.judge(
            "publish", manifest_sealed=True, sealed_digest=m, authorised_digest=m, published_digest=h("altered")
        ),
        "F-PRM-PROMOTION-AS-PUBLICATION",
    )


GOVERNED: dict[str, Any] = {
    "artifact_lifecycle": "SEALED",
    "validation_disposition": "ACCEPTED",
    "epistemic_status_assertions": ["D"],
    "evidence_dispositions": ["receipt:1", "receipt:2", "obligation:3"],
    "coherence_disposition": "checked<=3",
    "freshness_disposition": "stale",
}


@pytest.mark.requirement("GM-STS-010", "GM-STS-011", "GM-STS-012", "GM-KER-026")
def test_t_sts_010_011_t_gat_001_t_inv_006(kernel: KernelProcess) -> None:
    ok(kernel.judge("governed_state", subject=GOVERNED))
    refused(kernel.judge("governed_state", subject={**GOVERNED, "quality_score": 9}), "F-STS-COLLAPSED-REPORT")
    for axis in GOVERNED:
        refused(
            kernel.judge("governed_state", subject={k: v for k, v in GOVERNED.items() if k != axis}),
            "F-STS-COLLAPSED-REPORT",
        )
    refused(
        kernel.judge("governed_state", subject={**GOVERNED, "validation_disposition": "VALIDATED/E"}),
        "F-STS-COLLAPSED-REPORT",
    )
    refused(
        kernel.judge("governed_state", subject={**GOVERNED, "validation_disposition": "E"}), "F-STS-COLLAPSED-REPORT"
    )


@pytest.mark.requirement("GM-STS-007")
def test_t_sts_007(kernel: KernelProcess) -> None:
    assert ok(kernel.judge("record_comparison", subject={"status": "R", "relation_kind": "equivalence"})) == {
        "status": "R",
        "relation_kind": "equivalence",
    }
    assert ok(kernel.judge("record_comparison", subject={"status": "E", "relation_kind": "comparability"})) == {
        "status": "E",
        "relation_kind": "comparability",
    }
    refused(
        kernel.judge("record_comparison", subject={"status": "E", "relation_kind": "x", "relation_from_status": 1}),
        "F-STS-TEXT-IDENTITY",
    )


@pytest.mark.requirement("GM-STS-008")
def test_t_sts_008_admission(kernel: KernelProcess) -> None:
    a = {
        "dependent_ref": "a",
        "dependency_ref": "b",
        "world_map": "Identity",
        "scope_embedding": {},
        "relation_profile": "iso",
        "hypotheses": [],
        "freshness": "e",
    }
    ok(kernel.judge("admission", subject=a))
    for f in a:
        refused(kernel.judge("admission", subject={k: v for k, v in a.items() if k != f}), "F-STS-ADMISSION-INCOMPLETE")


@pytest.mark.requirement("GM-ART-059")
def test_t_sts_019() -> None:
    assert family_of("F-GAT-NOT-ATOMIC") == "GAT"
    with pytest.raises(UnregisteredFailure):
        family_of("F-NOSUCHFAMILY-X")
    with pytest.raises(UnregisteredFailure):
        family_of("E-GAT-1")


# --------------------------------------------------------------------------------------------- Chapter 5
@pytest.mark.requirement("GM-PRM-004", "GM-PRM-001")
def test_t_prm_001_t_the_006(kernel: KernelProcess) -> None:
    refused(kernel.judge("chain_step", link="validity", ground="completed-run"), "F-PRM-COMPLETION-AS-VALIDITY")
    refused(kernel.judge("chain_step", link="promotion", ground="kernel-receipt"), "F-PRM-VALIDITY-AS-PROMOTION")
    refused(kernel.judge("chain_step", link="publication", ground="gate-grant"), "F-PRM-PROMOTION-AS-PUBLICATION")
    ok(kernel.judge("chain_step", link="validity", ground="kernel-receipt"))
    ok(kernel.judge("chain_step", link="promotion", ground="gate-grant"))
    ok(kernel.judge("chain_step", link="publication", ground="publication-authorisation"))


@pytest.mark.requirement("GM-PRM-031")
def test_t_prm_011(kernel: KernelProcess) -> None:
    ok(kernel.judge("promotion_replay_history", states=["REQUEST_DRAFTED", "SUBJECT_SEALED", "MANIFEST_SEALED"]))
    refused(kernel.judge("promotion_replay_history", states=["CURRENT"]), "F-PRM-DOSSIER-SIGNED")
    refused(
        kernel.judge("promotion_replay_history", states=["REQUEST_DRAFTED", "MANIFEST_SEALED"]), "F-PRM-DOSSIER-SIGNED"
    )
    refused(
        kernel.judge(
            "promotion_replay_history", states=["REQUEST_DRAFTED", "SUBJECT_SEALED", "MANIFEST_SEALED", "CURRENT"]
        ),
        "F-PRM-DOSSIER-SIGNED",
    )


@pytest.mark.requirement("GM-ART-056", "GM-PRM-029")
def test_t_rcp_015(kernel: KernelProcess) -> None:
    r = {
        "subject_ref": "a",
        "affected_roles": ["lemma"],
        "affected_scope": {},
        "reason_code": "revoked",
        "dependency_snapshot": "snap",
    }
    ok(kernel.judge("retraction", subject=r))
    for f in ("subject_ref", "affected_roles", "affected_scope", "reason_code"):
        refused(kernel.judge("retraction", subject={k: v for k, v in r.items() if k != f}), "F-PRM-INPUT-ABSENT")


# --------------------------------------------------------------------------------------------- Chapter 6
SUCCESSOR: dict[str, Any] = {
    "review_ref": "review:1",
    "human_authorisation_ref": "auth:1",
    "migration_evidence_ref": "migration:1",
    "replay_ref": "replay:1",
    "predecessor_image_ref": "image:1",
    "migration_plan_ref": "plan:1",
}
STEPS = ["proposal", "migration_plan", "activation_request"]


@pytest.mark.requirement("GM-KER-014", "GM-KER-011")
@pytest.mark.parametrize(
    "aspect",
    ["executable_identity", "policy", "approved_axioms", "trust_anchors", "authorisation_rules", "rollback_image"],
)
def test_t_rot_004(kernel: KernelProcess, aspect: str) -> None:
    for path in ("workflow", "evolution-contract", "administration"):
        refused(kernel.judge("mutate_root", aspect=aspect, path=path), "F-ROT-MUTATION-IN-EPOCH")


@pytest.mark.requirement("GM-KER-015", "GM-PRM-009", "GM-PRM-032", "GM-PRM-033")
def test_t_rot_005_007_011_012(kernel: KernelProcess) -> None:
    ready = {"predecessor_restorable": True}
    ok(kernel.judge("activate_epoch", successor=SUCCESSOR, readiness=ready, steps=STEPS, executed_plans=["plan:1"]))
    for f in ("review_ref", "human_authorisation_ref", "migration_evidence_ref", "replay_ref", "predecessor_image_ref"):
        refused(
            kernel.judge(
                "activate_epoch",
                successor={k: v for k, v in SUCCESSOR.items() if k != f},
                readiness=ready,
                steps=STEPS,
                executed_plans=["plan:1"],
            ),
            "F-ROT-SUCCESSION-INCOMPLETE",
        )
    refused(
        kernel.judge(
            "activate_epoch",
            successor=SUCCESSOR,
            readiness={"predecessor_restorable": False},
            steps=STEPS,
            executed_plans=["plan:1"],
        ),
        "F-ROT-PREDECESSOR-UNRECOVERABLE",
    )
    refused(
        kernel.judge("activate_epoch", successor=SUCCESSOR, readiness=None, steps=STEPS, executed_plans=["plan:1"]),
        "F-ROT-SUCCESSION-INCOMPLETE",
    )
    refused(
        kernel.judge(
            "activate_epoch",
            successor=SUCCESSOR,
            readiness=ready,
            steps=["activation_request"],
            executed_plans=["plan:1"],
        ),
        "F-ROT-SUCCESSION-INCOMPLETE",
    )
    refused(
        kernel.judge("activate_epoch", successor=SUCCESSOR, readiness=ready, steps=STEPS, executed_plans=[]),
        "F-ROT-SUCCESSION-INCOMPLETE",
    )


@pytest.mark.requirement("GM-PRM-010")
def test_t_rot_008(kernel: KernelProcess) -> None:
    assert ok(kernel.judge("status_under_epoch", established="e", current="e+1", covered=[], result="r")) == "open"
    assert (
        ok(kernel.judge("status_under_epoch", established="e", current="e+1", covered=["r"], result="r"))
        == "established"
    )


@pytest.mark.requirement("GM-KER-043")
def test_t_rot_009(kernel: KernelProcess) -> None:
    ok(
        kernel.judge(
            "epoch_artifact", subject={"kind": "RootEpochCandidateArtifact", "proposed_binding_digest": h("b")}
        )
    )
    refused(
        kernel.judge("epoch_artifact", subject={"kind": "RootEpochArtifact", "proposed_binding_digest": h("b")}),
        "F-ROT-SUCCESSION-INCOMPLETE",
    )
    refused(
        kernel.judge("epoch_artifact", subject={"kind": "RootEpochCandidateArtifact"}), "F-ROT-SUCCESSION-INCOMPLETE"
    )


@pytest.mark.requirement("GM-ART-067")
def test_t_rot_010(kernel: KernelProcess) -> None:
    f = {
        "accepted_binding": binding(),
        "submitted_binding": binding("evolution"),
        "validator_identity": "v",
        "validator_environment": "env",
        "code": "F-BIND-DOMAIN-WRONG",
    }
    ok(kernel.judge("binding_failure", subject=f))
    for k in f:
        refused(kernel.judge("binding_failure", subject={x: y for x, y in f.items() if x != k}), "F-BIND-OMITTED")


@pytest.mark.requirement("GM-ART-011", "GM-ART-073")
def test_t_abs_009_t_bnd_007(kernel: KernelProcess) -> None:
    assert ok(kernel.judge("report_binding_failure", code="F-BIND-SUBSTITUTED", alias="ROOT_SWAP")) == {
        "code": "F-BIND-SUBSTITUTED",
        "alias": "ROOT_SWAP",
    }
    refused(kernel.judge("report_binding_failure", code="F-BIND-COMPONENT-X", alias="x"), "F-ABS-LOCAL-BINDING-CODE")
    refused(kernel.judge("report_binding_failure", code="ROOT_SWAP", alias="x"), "F-BIND-ALIAS-AS-CODE")


# --------------------------------------------------------------------------------------------- Chapter 7
@pytest.mark.requirement("GM-KER-045")
def test_t_slf_010(kernel: KernelProcess) -> None:
    for t in ("NonAuthoritativeActionRequest", "NonAuthoritativeRewardEvidence"):
        refused(kernel.judge("derive_decision", artifact_type=t), "F-SLF-AGGREGATE-AUTHORITY")
        ok(kernel.judge("generator_output", artifact_type=t))
    refused(kernel.judge("generator_output", artifact_type="ActionRequest"), "F-SLF-AGGREGATE-AUTHORITY")


@pytest.mark.requirement("GM-KER-046")
def test_t_slf_011_by_name(kernel: KernelProcess) -> None:
    r = {"evaluator": "v", "evaluator_version": "1", "evaluator_binding_ref": "b", "subject_ref": "a"}
    ok(kernel.judge("evaluation_report", subject=r, independence_basis="independence-record"))
    refused(
        kernel.judge("evaluation_report", subject=r, independence_basis="component-name"),
        "F-SLF-INDEPENDENCE-BY-PROCESS",
    )
    refused(
        kernel.judge(
            "evaluation_report",
            subject={k: v for k, v in r.items() if k != "evaluator_binding_ref"},
            independence_basis="independence-record",
        ),
        "F-SLF-INDEPENDENCE-BY-PROCESS",
    )


@pytest.mark.requirement("GM-KER-048")
def test_t_slf_013(kernel: KernelProcess) -> None:
    full = {"passport_id": "p", "fields": {}}
    ok(kernel.judge("passport", ref=h("p"), store=[{"ref": h("p"), "passport": full}]))
    refused(
        kernel.judge("passport", ref=h("p"), store=[{"ref": h("p"), "passport": {"passport_ref": h("q")}}]),
        "F-SLF-FLOW-SHORTCUT",
    )
    refused(kernel.judge("passport", ref="passport-by-name", store=[]), "F-SLF-FLOW-SHORTCUT")


@pytest.mark.requirement("GM-KER-044")
def test_t_slf_009(kernel: KernelProcess) -> None:
    ok(kernel.judge("state", subject={"state_id": "s", "module_version": "1", "parent_states": []}))
    refused(kernel.judge("state", subject={"state_id": "s", "parent_states": []}), "F-SLF-FLOW-SHORTCUT")
    ok(kernel.judge("observation", subject={"observed_state": "s", "observer": "o"}))
    refused(kernel.judge("observation", subject={"observed_state": "s"}), "F-SLF-FLOW-SHORTCUT")


# --------------------------------------------------------------------------------------------- Chapters 1, 3
@pytest.mark.requirement("GM-KER-032")
def test_t_ifc_003(kernel: KernelProcess) -> None:
    c = {"snapshot_digest": h("snap"), "method": "locator-resolution", "found_on_page": True}
    assert ok(kernel.judge("resolve_citation", subject=c))["verdict"] == "LOCATOR_VERIFIED"
    refused(kernel.judge("resolve_citation", subject={**c, "snapshot_digest": "latest"}), "F-REG-SNAPSHOT-UNNAMED")
    for m in ("retrieval-rank", "filename-resemblance"):
        refused(kernel.judge("resolve_citation", subject={**c, "method": m}), "F-STS-E-WITHOUT-SOURCE")


@pytest.mark.requirement("GM-KER-036")
def test_t_smc_003(kernel: KernelProcess) -> None:
    assert ok(kernel.judge("acceptance_holds", accepted=h("s1"), current=h("s1"))) is True
    assert ok(kernel.judge("acceptance_holds", accepted=h("s1"), current=h("s2"))) is False


@pytest.mark.requirement("GM-KER-031")
def test_t_ifc_002(kernel: KernelProcess) -> None:
    e = {"antecedent": h("a"), "consequent": h("b"), "edge_type": "uses"}
    ok(kernel.judge("link_provenance", subject=e, existing=[], as_evidence=False))
    refused(
        kernel.judge(
            "link_provenance",
            subject={"antecedent": h("b"), "consequent": h("a"), "edge_type": "uses"},
            existing=[e],
            as_evidence=False,
        ),
        "F-ENV-EDGE-UNTYPED",
    )
    refused(
        kernel.judge("link_provenance", subject={**e, "edge_type": "uses-inverse"}, existing=[], as_evidence=False),
        "F-ENV-EDGE-UNTYPED",
    )
    refused(kernel.judge("link_provenance", subject=e, existing=[], as_evidence=True), "F-PRM-VALIDITY-AS-PROMOTION")


@pytest.mark.requirement("GM-PRM-019")
def test_t_pln_010_act(kernel: KernelProcess) -> None:
    ident = {
        "principal": "p",
        "principal_kind": "human",
        "authority_roles": ["external_authority"],
        "authority_epoch": "e",
        "allowed_inputs": ["PromotionDossier"],
        "allowed_dispositions": ["AUTHORIZED"],
    }
    ok(kernel.judge("authority_act", subject=ident, input="PromotionDossier", disposition="AUTHORIZED"))
    refused(
        kernel.judge("authority_act", subject=ident, input="Telemetry", disposition="AUTHORIZED"),
        "F-PLN-CAP-UNASSIGNED",
    )
    refused(
        kernel.judge("authority_act", subject=ident, input="PromotionDossier", disposition="ROLLED_BACK"),
        "F-PLN-CAP-UNASSIGNED",
    )


@pytest.mark.requirement("GM-KER-041", "GM-KER-042")
def test_t_pln_012_013(kernel: KernelProcess) -> None:
    w = {"source_ref": "s", "target_ref": "t", "direction": "source_to_target"}
    ok(kernel.judge("use_witness", subject=w, required_direction="source_to_target"))
    refused(kernel.judge("use_witness", subject=w, required_direction="target_to_source"), "F-STS-E-WITHOUT-SOURCE")
    card = {
        "normalised_statement": "s",
        "hypotheses": [],
        "ambient_world": "w",
        "binders": [],
        "quantifiers": [],
        "conclusion": "c",
        "source_locator": "l",
    }
    task = {"binders": [], "hypotheses": [], "quantifiers": [], "source_claim_ref": "c"}
    ok(kernel.judge("card", card=card, task=task))
    refused(
        kernel.judge("card", card={k: v for k, v in card.items() if k != "binders"}, task=task),
        "F-STS-E-WITHOUT-SOURCE",
    )
    refused(
        kernel.judge("card", card=card, task={k: v for k, v in task.items() if k != "quantifiers"}),
        "F-STS-E-WITHOUT-SOURCE",
    )


@pytest.mark.requirement("GM-KER-030")
def test_t_ifc_001() -> None:
    spec_ch = PROJECT / "work" / "spec" / "draft" / "Part_I_Constitution" / "01-ch01.md"
    if not spec_ch.exists():
        pytest.skip("the specification source is published as a PDF, not in this repository")
    src = spec_ch.read_text(encoding="utf-8")
    table = src[src.index("### §1.6") : src.index("### §1.7")]
    printed = []
    for line in table.splitlines():
        m = re.match(r"^\| `(\w+)` \| `(.+)` \| (.+) \|$", line)
        if m:
            printed.append((m.group(1), m.group(2).replace("\\|", "|"), m.group(3)))
    assert printed == [(i.name, i.signature, i.authority_note) for i in WAIST]
    assert len(printed) == 8
    assert require_note("GetArtifact", WAIST[0].authority_note) == WAIST[0]
    with pytest.raises(WaistRefusal):
        require_note("GetArtifact", "reads, and may update the lifecycle")


# --------------------------------------------------------------------------------------------- Chapters 8, 25, 26
@pytest.mark.requirement("GM-ART-010")
def test_t_abs_008(kernel: KernelProcess) -> None:
    for k in ("uncertainty-estimate", "failure-handler", "abstention"):
        refused(kernel.judge("discharge", evidence_kind=k), "F-ABS-UNCERTAINTY-AS-CONFIDENCE")
    ok(kernel.judge("discharge", evidence_kind="kernel-proof"))


@pytest.mark.requirement("GM-ART-062", "GM-ART-061")
def test_t_abs_012(kernel: KernelProcess) -> None:
    a = {
        "abstention_id": "a",
        "decision": "promote lemma 3",
        "attempted_action": "prove",
        "reason_code": "budget",
        "required_evidence": ["proof"],
        "unavailable": ["proof"],
        "scope": {},
        "known_scope": {"n": "<= 10"},
        "unsupported_scope": {"n": "> 10"},
        "partial_evidence": ["lemma:1", "lemma:2"],
        "resources_consumed": {},
        "retry_conditions": ["depth 20"],
        "authorisation_effect": "None",
    }
    ok(kernel.judge("abstention", subject=a))
    for f in ("partial_evidence", "reason_code", "unsupported_scope"):
        refused(
            kernel.judge("abstention", subject={k: v for k, v in a.items() if k != f}), "F-ABS-ABSTENTION-INCOMPLETE"
        )


@pytest.mark.requirement("GM-ART-040")
def test_t_rcp_006(kernel: KernelProcess) -> None:
    ok(kernel.judge("antecedence", issued_at=10, refs=[{"ref": "a", "seq": 3}, {"ref": "b", "seq": 9}]))
    refused(
        kernel.judge("antecedence", issued_at=10, refs=[{"ref": "consumer", "seq": 11}]), "F-RCP-CONSUMER-REFERENCED"
    )
    refused(kernel.judge("amend_issued", receipt="r"), "F-RCP-CONSUMER-REFERENCED")


@pytest.mark.requirement("GM-ART-041")
def test_t_rcp_007(kernel: KernelProcess) -> None:
    ok(kernel.judge("classify", kind="FailureCertificate", constructor="search-exhausted"))
    ok(kernel.judge("classify", kind="ObstructionArtifact", constructor="MissingConstruction"))
    refused(
        kernel.judge("classify", kind="FailureCertificate", constructor="MissingConstruction"),
        "F-RCP-OBSTRUCTION-AS-FAILURE",
    )
    refused(
        kernel.judge("classify", kind="ObstructionArtifact", constructor="search-exhausted"),
        "F-RCP-OBSTRUCTION-AS-FAILURE",
    )


MIGRATION: dict[str, Any] = {
    "total_on_declared_fragment": True,
    "emits_new_canonical_artifact": True,
    "preserves_lineage": True,
    "records_losses_and_defaults": True,
    "passes_successor_validators": True,
    "rewrites_in_place": False,
    "receipts": [{"replayed": True}, {"transport_witness_accepted": True}],
}


@pytest.mark.requirement("GM-ART-068")
def test_t_reg_008(kernel: KernelProcess) -> None:
    ok(kernel.judge("migration", subject=MIGRATION))
    refused(
        kernel.judge("migration", subject={**MIGRATION, "records_losses_and_defaults": False}), "F-REG-JUDGMENT-ABSENT"
    )
    refused(
        kernel.judge("migration", subject={**MIGRATION, "receipts": [{"replayed": False}]}), "F-REG-JUDGMENT-ABSENT"
    )
    refused(kernel.judge("migration", subject={**MIGRATION, "rewrites_in_place": True}), "F-ENV-SEALED-MUTATED")
