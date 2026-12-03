"""Part III conformance tests through the Lean kernel (`judge`): Chapters 20-26."""

from __future__ import annotations

from typing import Any

import pytest
from builders import EPOCH, binding, deep, envelope, h, registration, trace_header, value_ref, world

from gaimua import outcome
from gaimua.identity import binding_digest, payload_id, record_id, seal_ids
from gaimua.kernel_client import KernelProcess
from gaimua.store import merkle

pytestmark = pytest.mark.lean


def ok(o: outcome.Outcome) -> None:
    assert isinstance(o, outcome.Success), o


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


# ------------------------------------------------------------------------------------------------- Chapter 20
ENVELOPE_FIELDS = [
    "record_id",
    "payload_id",
    "artifact_type",
    "schema_version",
    "payload",
    "trace_header",
    "lifecycle_state",
    "provenance_edges",
]
TRACE_FIELDS = [
    "architecture_id",
    "foundation_refs",
    "source_lineage",
    "formal_meaning",
    "scope_and_bound",
    "preservation_profile",
    "epistemic_status",
    "proof_or_failure_refs",
]


@pytest.mark.requirement("GM-ART-019")
@pytest.mark.parametrize("field", ENVELOPE_FIELDS)
def test_t_env_001(kernel: KernelProcess, field: str) -> None:
    e = envelope()
    del e[field]
    refused(kernel.judge("envelope", subject=e, intake=True), "F-ENV-FIELD-ABSENT")


@pytest.mark.requirement("GM-ART-019", "GM-ART-020")
def test_envelope_accepted(kernel: KernelProcess) -> None:
    ok(kernel.judge("envelope", subject=envelope(), intake=True))


@pytest.mark.requirement("GM-ART-020")
def test_t_env_002(kernel: KernelProcess) -> None:
    e = envelope()
    e["payload_id"] = h("not the payload")
    refused(kernel.judge("envelope", subject=e, intake=True), "F-ENV-PAYLOAD-ADDRESS-MISMATCH")
    a = envelope({"n": 1})
    b = envelope({"n": 1}, artifact_type="gaimua.test/other")
    c = envelope({"n": 1}, trace_header=trace_header(architecture_id="other"))
    assert a["payload_id"] == c["payload_id"]
    assert len({a["record_id"], b["record_id"], c["record_id"]}) == 3


@pytest.mark.requirement("GM-ART-021", "GM-KER-029", "GM-KER-021")
@pytest.mark.parametrize("field", TRACE_FIELDS)
def test_t_env_003(kernel: KernelProcess, field: str) -> None:
    th = trace_header()
    del th[field]
    refused(kernel.judge("envelope", subject=envelope(trace_header=th), intake=True), "F-ENV-FIELD-ABSENT")


@pytest.mark.requirement("GM-ART-021", "GM-KER-029")
def test_t_env_003_silent_disposition(kernel: KernelProcess) -> None:
    th = trace_header()
    del th["transformation_ref_disposition"]
    refused(kernel.judge("envelope", subject=envelope(trace_header=th), intake=True), "F-ENV-DISPOSITION-SILENT")
    th = trace_header(transformation_ref_disposition=["transformation:normalise"])
    ok(kernel.judge("envelope", subject=envelope(trace_header=th), intake=True))


@pytest.mark.requirement("GM-KER-021")
def test_t_inv_001_foundation(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("envelope", subject=envelope(trace_header=trace_header(foundation_refs=[])), intake=True),
        "F-ENV-FIELD-ABSENT",
    )


@pytest.mark.requirement("GM-ART-022")
def test_t_env_004_meaning_not_inferred(kernel: KernelProcess) -> None:
    th = trace_header()
    del th["formal_meaning"]
    o = refused(kernel.judge("envelope", subject=envelope(trace_header=th), intake=True), "F-ENV-FIELD-ABSENT")
    assert "formal_meaning" in o.detail


@pytest.mark.requirement("GM-ART-023")
def test_t_env_005(kernel: KernelProcess) -> None:
    e = envelope(provenance_edges=[{"antecedent": "lemma-by-name", "edge_type": "uses"}])
    refused(kernel.judge("envelope", subject=e, intake=True), "F-ENV-EDGE-BY-NAME")
    e = envelope(provenance_edges=[{"antecedent": h("a")}])
    refused(kernel.judge("envelope", subject=e, intake=True), "F-ENV-EDGE-UNTYPED")


@pytest.mark.requirement("GM-ART-028")
def test_t_env_010(kernel: KernelProcess) -> None:
    refused(kernel.judge("envelope", subject=envelope(lifecycle_state="SEALED"), intake=True), "F-ENV-INTAKE-SEALED")


@pytest.mark.requirement("GM-ART-072")
def test_t_env_011_identity_preserved(kernel: KernelProcess) -> None:
    e = envelope()
    del e["trace_header"]["epistemic_status"]
    o = kernel.call("judge", {"judgment": "envelope", "subject": e, "intake": True})
    assert isinstance(o.outcome, outcome.Rejection)
    assert o.result["outcome"]["submitted_identity"] == e["record_id"]


@pytest.mark.requirement("GM-KER-034", "GM-ART-024")
@pytest.mark.parametrize(
    ("machine", "src", "dst"),
    [
        ("artifact", "SEALED", "DRAFTED"),
        ("artifact", "DRAFTED", "SEALED"),
        ("event", "RECEIVED", "APPLIED"),
        ("citation", "RECORDED", "ACCEPTED"),
        ("replay", "QUEUED", "MATCH"),
        ("artifact", "RETRACTED", "SEALED"),
    ],
)
def test_t_smc_001(kernel: KernelProcess, machine: str, src: str, dst: str) -> None:
    refused(kernel.judge("transition", machine=machine, **{"from": src, "to": dst}), "F-ENV-SEALED-MUTATED")


@pytest.mark.requirement("GM-KER-037")
def test_t_smc_004_divergence_admitted(kernel: KernelProcess) -> None:
    ok(kernel.judge("transition", machine="replay", **{"from": "COMPARED", "to": "DIVERGED"}))


@pytest.mark.requirement("GM-ART-053")
def test_t_rcp_012(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("receipt_history", states=["SOURCE_BOUND", "TARGET_BOUND", "PROOF_CANDIDATE"]),
        "F-RCP-FIELD-ABSENT",
    )
    ok(
        kernel.judge(
            "receipt_history",
            states=[
                "SOURCE_BOUND",
                "TARGET_BOUND",
                "FIDELITY_CHECKED",
                "PROOF_CANDIDATE",
                "KERNEL_REPLAYED",
                "RECEIPT_ISSUED",
            ],
        )
    )


# ------------------------------------------------------------------------------------------------- Chapter 21
def attack(kind: str) -> tuple[dict[str, Any], str]:
    b = binding()
    entries = b["ordered_stable_root_role_value_refs"]
    match kind:
        case "partial":
            b["ordered_stable_root_role_value_refs"] = entries[:6]
            return b, "F-BIND-OMITTED"
        case "reordered":
            entries[0], entries[1] = entries[1], entries[0]
            return b, "F-BIND-DUPLICATE"
        case "alias-role":
            entries[3]["canonical_role"] = "safety-policy root"
            return b, "F-BIND-ROLE-ALIAS"
        case "identifier-as-value":
            entries[0]["root_value_ref"]["artifact_ref"] = "V5-ROOT-PROOF-KERNEL-AXIOMS"
            return b, "F-BIND-ID-AS-VALUE"
        case "domain-shifted":
            b["digest_domain"] = "GAI-MUA/V6/CONSTITUTIONAL-BINDING/v1"
            return b, "F-BIND-DOMAIN-WRONG"
        case "legacy":
            b["digest_domain"] = "GAI-MUA/V5/ROOT-SET/v1"
            return b, "F-BIND-LEGACY-FORM"
        case "duplicate-values":
            entries[1]["root_value_ref"] = deep(entries[0]["root_value_ref"])
            return b, "F-BIND-DUPLICATE"
        case "epoch-mismatch":
            entries[2]["root_value_ref"]["root_epoch_id"] = "GAI-MUA-2025-01-01"
            return b, "F-BIND-SUBSTITUTED"
        case "joint-substitution":
            # internally consistent: a value from another registration, digest recomputed by the attacker
            entries[1]["root_value_ref"] = value_ref(99)
            b["constitutional_binding_digest"] = binding_digest("envelope", EPOCH, entries)
            return b, "F-BIND-SUBSTITUTED"
        case "digest-substituted":
            b["constitutional_binding_digest"] = h("stored digest alone")
            return b, "F-BIND-SUBSTITUTED"
        case _:
            raise AssertionError(kind)


@pytest.mark.requirement("GM-ART-002", "GM-ART-030", "GM-ART-031", "GM-ART-032", "GM-ART-033", "GM-ART-034")
@pytest.mark.parametrize(
    "kind",
    [
        "partial",
        "reordered",
        "alias-role",
        "identifier-as-value",
        "domain-shifted",
        "legacy",
        "duplicate-values",
        "epoch-mismatch",
        "joint-substitution",
        "digest-substituted",
    ],
)
def test_t_rot_006_t_bnd(kernel: KernelProcess, kind: str) -> None:
    b, code = attack(kind)
    refused(kernel.judge("binding", subject=b, **{"class": "envelope"}, registration=registration()), code)


@pytest.mark.requirement("GM-ART-002", "GM-ART-029", "GM-ART-034")
def test_binding_accepted(kernel: KernelProcess) -> None:
    ok(kernel.judge("binding", subject=binding(), **{"class": "envelope"}, registration=registration()))
    ok(kernel.judge("binding", subject=binding("evolution"), **{"class": "evolution"}, registration=registration()))


@pytest.mark.requirement("GM-ART-034")
def test_t_bnd_006_unregistered_epoch(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("binding", subject=binding(), **{"class": "envelope"}, registration=None),
        "F-BIND-EPOCH-UNREGISTERED",
    )


@pytest.mark.requirement("GM-ART-031")
def test_t_bnd_003_epoch_even_if_registered(kernel: KernelProcess) -> None:
    # the registration itself carries the mixed-epoch value: only the epoch rule refuses it
    b = binding()
    entries = b["ordered_stable_root_role_value_refs"]
    entries[2]["root_value_ref"]["root_epoch_id"] = "GAI-MUA-2025-01-01"
    b["constitutional_binding_digest"] = binding_digest("envelope", EPOCH, entries)
    reg = {"epoch": EPOCH, "values": [e["root_value_ref"] for e in entries]}
    refused(kernel.judge("binding", subject=b, **{"class": "envelope"}, registration=reg), "F-BIND-SUBSTITUTED")


@pytest.mark.requirement("GM-ART-033")
def test_t_bnd_005_wrong_class(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("binding", subject=binding("evolution"), **{"class": "envelope"}, registration=registration()),
        "F-BIND-DOMAIN-WRONG",
    )
    refused(
        kernel.judge("binding", subject=binding("envelope"), **{"class": "evolution"}, registration=registration()),
        "F-BIND-DOMAIN-WRONG",
    )


# --------------------------------------------------------------------------- Problem 12: deterministic identity
@pytest.mark.requirement("GM-ART-018", "GM-ART-020", "GM-ART-032")
def test_problem12_identities_agree(kernel: KernelProcess) -> None:
    payloads: list[Any] = [
        None,
        True,
        0,
        -(2**53 - 1),
        "é",
        "é",
        "\U0001d44e",
        [],
        {},
        [1, [2, [3]]],
        {"b": 1, "a": [True, None, "x"]},
        {"€": 1, "\r": 2, "\U0001f600": 3},
    ]
    for i, p in enumerate(payloads):
        e = envelope({"value": p, "i": i})
        o = kernel.judge("envelope_ids", subject=e)
        assert isinstance(o, outcome.Success)
        assert o.value == {
            "payload_id": payload_id(e["artifact_type"], e["schema_version"], e["payload"]),
            "record_id": record_id(e),
        }
    for cls in ("envelope", "evolution"):
        b = binding(cls)
        o = kernel.judge(
            "binding_digest", **{"class": cls}, epoch=EPOCH, entries=b["ordered_stable_root_role_value_refs"]
        )
        assert isinstance(o, outcome.Success)
        assert o.value == b["constitutional_binding_digest"]


# ------------------------------------------------------------------------------------------- Chapters 22-24
@pytest.mark.requirement("GM-WLD-004")
def test_t_wld_003(kernel: KernelProcess) -> None:
    ok(kernel.judge("world", subject=world()))
    w = world()
    del w["locality"]
    refused(kernel.judge("world", subject=w), "F-WLD-LOCALITY-SILENT")
    w = world()
    del w["logic_profile"]
    refused(kernel.judge("world", subject=w), "F-WLD-FIELD-ABSENT")


@pytest.mark.requirement("GM-WLD-005")
def test_t_wld_004(kernel: KernelProcess) -> None:
    old = world()
    refused(kernel.judge("world_succession", old=old, new=world(logic_profile="intuitionistic")), "F-WLD-EDITED")
    edited_in_place = world(supersedes="1", logic_profile="intuitionistic")
    refused(kernel.judge("world_succession", old=old, new=edited_in_place), "F-WLD-EDITED")
    ok(
        kernel.judge(
            "world_succession", old=old, new=world(world_version="2", supersedes="1", logic_profile="intuitionistic")
        )
    )


@pytest.mark.requirement("GM-WLD-006")
def test_t_wld_005(kernel: KernelProcess) -> None:
    refused(kernel.judge("height", established="ordinary", world="infinity-categorical"), "F-WLD-HEIGHT-TRANSFERRED")


CANDIDATE = {
    "world_contract_ref": "c",
    "proposal_id": "p",
    "predecessor_world_refs": ["W"],
    "obstruction_refs": ["o:1"],
    "operator_profile_refs": ["op"],
    "inherited_structures": [],
    "added_structures": ["F_p2"],
    "modified_structures": [],
    "forgotten_structures": [],
    "changed_assumptions": [],
    "recovery_map_candidates": [],
    "transport_map_candidates": [],
    "identity_policy": "preserve",
    "supported_probe_fragment": {},
    "excluded_claims": [],
    "consistency_obligations": [],
    "coherence_obligations": [],
    "admission_checks": ["check:1"],
    "epistemic_ceiling": "R",
    "trace_header": trace_header(),
}


@pytest.mark.requirement("GM-WLD-007")
def test_t_wld_006(kernel: KernelProcess) -> None:
    ok(kernel.judge("candidate_world", subject=CANDIDATE))
    refused(
        kernel.judge("candidate_world", subject={**CANDIDATE, "obstruction_refs": []}), "F-WLD-CANDIDATE-UNMOTIVATED"
    )
    c = deep(CANDIDATE)
    del c["forgotten_structures"]
    refused(kernel.judge("candidate_world", subject=c), "F-WLD-DELTA-INCOMPLETE")
    refused(kernel.judge("candidate_world", subject={**CANDIDATE, "epistemic_ceiling": "E"}), "F-WLD-CEILING-EXCEEDED")


@pytest.mark.requirement("GM-WLD-008")
def test_t_wld_007(kernel: KernelProcess) -> None:
    refused(kernel.judge("promote_candidate", ceiling="R", target="E"), "F-WLD-CEILING-EXCEEDED")
    refused(kernel.judge("admit_candidate", subject=CANDIDATE, passed=[]), "F-WLD-ADMITTED-WITHOUT-CHECKS")
    ok(kernel.judge("admit_candidate", subject=CANDIDATE, passed=["check:1"]))


@pytest.mark.requirement("GM-WLD-009")
def test_t_wld_008(kernel: KernelProcess) -> None:
    ok(kernel.judge("identity_transport", policy="preserve", witness=False))
    ok(kernel.judge("identity_transport", policy="quotient-with-witness", witness=True))
    refused(
        kernel.judge("identity_transport", policy="quotient-with-witness", witness=False), "F-WLD-IDENTITY-UNDECLARED"
    )
    for p in ("fresh-copy", "non-identifying-link"):
        refused(kernel.judge("identity_transport", policy=p, witness=True), "F-WLD-IDENTITY-TRANSPORTED")


MAP = {
    "map_id": "m",
    "source_world": "W1",
    "target_world": "W2",
    "variance": "covariant",
    "universe_shift": {"shifted": False},
    "preservation_profile": {},
}
PROFILE = {
    "preserved": ["finiteness"],
    "lost": ["order"],
    "unknown": ["descent"],
    "forbidden": ["effective-descent"],
    "witness_refs": {"finiteness": "w:1", "order": "obligation:2"},
}
RECEIPT = {
    "subject_ref": "a",
    "map_ref": "m",
    "profile_ref": "p",
    "properties_used": ["finiteness"],
    "equality_strength": "isomorphism",
    "variance_applied": {"reversed": False},
    "status_after": "R",
    "does_not_establish": "anything about W1",
}


@pytest.mark.requirement("GM-WLD-010")
def test_t_map_001(kernel: KernelProcess) -> None:
    refused(kernel.judge("map", subject={k: v for k, v in MAP.items() if k != "target_world"}), "F-MAP-UNDIRECTED")
    refused(
        kernel.judge("equivalence", subject={"forward_map": "f", "backward_map": "g"}), "F-MAP-EQUIVALENCE-PRIMITIVE"
    )
    ok(
        kernel.judge(
            "equivalence",
            subject={
                "forward_map": "f",
                "backward_map": "g",
                "composite_forward_backward": "w1",
                "composite_backward_forward": "w2",
            },
        )
    )


@pytest.mark.requirement("GM-WLD-011", "GM-WLD-002")
def test_t_map_002(kernel: KernelProcess) -> None:
    ok(kernel.judge("profile", subject=PROFILE))
    for f in PROFILE:
        refused(
            kernel.judge("profile", subject={k: v for k, v in PROFILE.items() if k != f}), "F-MAP-PROFILE-INCOMPLETE"
        )
    refused(
        kernel.judge("profile", subject={**PROFILE, "preserved": ["finiteness", "descent"]}), "F-MAP-WITNESS-ABSENT"
    )


@pytest.mark.requirement("GM-WLD-012", "GM-WLD-013", "GM-WLD-014", "GM-WLD-016")
def test_t_map_003_to_007(kernel: KernelProcess) -> None:
    def tr(m: Any = MAP, r: Any = RECEIPT, s: str = "R", st: str = "isomorphism") -> outcome.Outcome:
        return kernel.judge("transport", map=m, profile=PROFILE, receipt=r, source_status=s, source_strength=st)

    ok(tr())
    refused(tr(r={**RECEIPT, "properties_used": ["descent"]}), "F-MAP-UNKNOWN-RELIED-ON")
    refused(tr(r={**RECEIPT, "inferences": ["effective-descent"]}), "F-MAP-FORBIDDEN-INFERENCE")
    contra = {**MAP, "variance": "contravariant"}
    refused(tr(m=contra), "F-MAP-VARIANCE-UNAPPLIED")
    ok(tr(m=contra, r={**RECEIPT, "variance_applied": {"reversed": True}}))
    refused(tr(m={**MAP, "universe_shift": {"shifted": True}}), "F-MAP-UNIVERSE-SILENT")
    refused(tr(r={**RECEIPT, "status_after": "E"}), "F-MAP-STRENGTH-RAISED")
    refused(tr(r={**RECEIPT, "equality_strength": "equality"}), "F-MAP-STRENGTH-RAISED")


@pytest.mark.requirement("GM-WLD-015")
def test_t_map_006(kernel: KernelProcess) -> None:
    b: dict[str, Any] = {
        "forward_map": "f",
        "return_candidates": [],
        "return_obligations": [],
        "recovery_disposition": "Surrendered",
        "preservation_profile": PROFILE,
    }
    ok(kernel.judge("bridge", subject=b))
    refused(
        kernel.judge("bridge", subject={k: v for k, v in b.items() if k != "recovery_disposition"}),
        "F-MAP-RECOVERY-IMPLICIT",
    )


@pytest.mark.requirement("GM-WLD-017", "GM-WLD-018")
def test_t_asm_001_002(kernel: KernelProcess) -> None:
    c = {
        "closure_id": "c",
        "direct_hypotheses": ["char 0"],
        "inherited_hypotheses": [],
        "closure_complete": False,
        "conflicts": [],
    }
    refused(kernel.judge("assumption_closure", subject=c), "F-ASM-CLOSURE-SHALLOW")
    refused(
        kernel.judge("assumption_closure", subject={**c, "closure_complete": True, "conflicts": [["a", "b"]]}),
        "F-ASM-CLOSURE-CONFLICT",
    )
    ok(kernel.judge("assumption_closure", subject={**c, "closure_complete": True}))
    refused(
        kernel.judge("apply_under", result_hypotheses=["char 0", "smooth"], application_hypotheses=["char 0"]),
        "F-ASM-CLOSURE-MISMATCH",
    )


@pytest.mark.requirement("GM-WLD-019", "GM-KER-024", "GM-WLD-022", "GM-KER-009", "GM-PRM-008")
def test_t_asm_003_006_t_pln_003(kernel: KernelProcess) -> None:
    s: dict[str, Any] = {
        "scope_kind": "Universal",
        "domain": "curves over F_q",
        "parameters": {},
        "resource_envelope": {},
        "termination": "Bounded",
        "non_promotion_ceiling": "C",
    }
    refused(kernel.judge("scope", subject=s, evidence_kind="finite"), "F-ASM-SCOPE-OVERSTATED")
    refused(
        kernel.judge("scope", subject={k: v for k, v in s.items() if k != "termination"}, evidence_kind="finite"),
        "F-ASM-SCOPE-INCOMPLETE",
    )
    refused(
        kernel.judge("conclude", certified="Instance", requested="Universal", finite_domain=True),
        "F-ASM-FINITE-GENERALISED",
    )
    refused(
        kernel.judge("conclude", certified="Family", requested="Universal", finite_domain=False), "F-PLN-SCOPE-EXCEEDED"
    )
    ok(kernel.judge("conclude", certified="Family", requested="Instance", finite_domain=True))


@pytest.mark.requirement("GM-WLD-020", "GM-WLD-021")
def test_t_asm_004_005(kernel: KernelProcess) -> None:
    base = {"instance_ref": "i", "fragment_ref": "f", "determination_method": "m"}
    ok(kernel.judge("support", subject={**base, "support": "supported"}))
    ok(kernel.judge("support", subject={**base, "support": "near_boundary", "measure": "distance 1"}))
    refused(kernel.judge("support", subject={**base, "support": "near_boundary"}), "F-ASM-PROXIMITY-UNMEASURED")
    for c in ("out_of_distribution", "support_unknown"):
        refused(kernel.judge("support", subject={**base, "support": c}), "F-ASM-OOD-PROCEEDED")


# ------------------------------------------------------------------------------------------------- Chapter 25
RCPT = {
    "receipt_id": "r",
    "source_claim_ref": "c",
    "target_hash": h("t"),
    "environment_id": "env",
    "kernel_identity": h("kernel"),
    "proof_hash": h("p"),
    "fidelity_mode": "exact",
    "axiom_closure_hash": h("a"),
    "issuer_identity": "i",
    "issued_at": "2026-11-20T00:00:00Z",
}


@pytest.mark.requirement("GM-ART-035")
def test_t_rcp_001(kernel: KernelProcess) -> None:
    ok(kernel.judge("receipt", subject=RCPT))
    for f in RCPT:
        refused(kernel.judge("receipt", subject={k: v for k, v in RCPT.items() if k != f}), "F-RCP-FIELD-ABSENT")
    refused(kernel.judge("receipt", subject={**RCPT, "kernel_identity": "Lean 4.36.0-rc2"}), "F-RCP-IDENTIFIER-INEXACT")


@pytest.mark.requirement("GM-ART-049")
def test_t_rcp_008(kernel: KernelProcess) -> None:
    env = {
        "environment_id": "e",
        "formal_language": "Lean 4",
        "prover_version": "4.36.0-rc2",
        "kernel_identity": h("k"),
        "library_snapshot": "mathlib b7fb16a",
    }
    ok(kernel.judge("environment", subject=env))
    refused(kernel.judge("environment", subject={**env, "kernel_identity": "4.36.0-rc2"}), "F-RCP-IDENTIFIER-INEXACT")


CERT = {
    "certificate_id": "c",
    "failed_stage": "search",
    "subject_ref": "s",
    "failure_constructor": "search-exhausted",
    "offending_ref_or_field": "node:12",
    "causal_refs": [],
    "retryability": "RetryableWithDelta",
    "retry_delta": {"depth": 20},
    "scope": {},
    "budget_ref": "b",
    "partial_artifact_refs": ["lemma:1"],
    "unresolved_obligation_refs": [],
    "diagnostic": "d",
    "producer_identity": "p",
    "trace_header": trace_header(),
}


@pytest.mark.requirement("GM-ART-038", "GM-ART-039")
def test_t_rcp_004_005(kernel: KernelProcess) -> None:
    ok(kernel.judge("certificate", subject=CERT))
    for f in ("failure_constructor", "offending_ref_or_field", "partial_artifact_refs"):
        refused(kernel.judge("certificate", subject={k: v for k, v in CERT.items() if k != f}), "F-RCP-FIELD-ABSENT")
    refused(
        kernel.judge("certificate", subject={k: v for k, v in CERT.items() if k != "retry_delta"}),
        "F-RCP-RETRY-UNJUDGED",
    )


@pytest.mark.requirement("GM-ART-050")
def test_t_rcp_009(kernel: KernelProcess) -> None:
    a: dict[str, Any] = {
        "environment_ref": "env",
        "root_declaration": "t",
        "dependency_closure_ref": "d",
        "axioms_found": [],
        "complete": False,
    }
    refused(kernel.judge("axiom_closure", subject=a), "F-RCP-AXIOM-CLOSURE-ABSENT")


@pytest.mark.requirement("GM-ART-051", "GM-ART-052")
def test_t_rcp_010_011(kernel: KernelProcess) -> None:
    m: dict[str, Any] = {
        "artifacts": [],
        "tools": [],
        "configuration": {},
        "clocks": {"pinned": True},
        "randomness": {"seed": 1},
        "external_inputs": [],
    }
    j = {"manifest_ref": "m", "comparison_profile": "bytes", "outcome": "DIVERGED"}
    refused(kernel.judge("replay", manifest=m, judgment_record=j), "F-RCP-UNREPLAYABLE")
    ok(kernel.judge("replay", manifest=m, judgment_record={**j, "divergence_class": "harness"}))
    refused(
        kernel.judge("replay", manifest={**m, "clocks": {"pinned": False}}, judgment_record=j), "F-RCP-UNREPLAYABLE"
    )
    refused(
        kernel.judge("replay", manifest=m, judgment_record={"manifest_ref": "m", "outcome": "MATCH"}),
        "F-RCP-UNREPLAYABLE",
    )


@pytest.mark.requirement("GM-KER-033", "GM-KER-023")
def test_t_ifc_004(kernel: KernelProcess) -> None:
    fid = {"verdict": "Faithful", "target_hash": h("t")}
    rep = {"outcome": "MATCH", "target_hash": h("t"), "environment_id": "env"}
    clo: dict[str, Any] = {
        "environment_ref": "env",
        "root_declaration": "t",
        "dependency_closure_ref": "d",
        "axioms_found": [],
        "complete": True,
    }
    ok(kernel.judge("issue_receipt", fidelity=fid, replay=rep, axiom_closure=clo))
    refused(kernel.judge("issue_receipt", fidelity=None, replay=rep, axiom_closure=clo), "F-RCP-FIELD-ABSENT")
    refused(kernel.judge("issue_receipt", fidelity=fid, replay=None, axiom_closure=clo), "F-RCP-FIELD-ABSENT")
    refused(kernel.judge("issue_receipt", fidelity=fid, replay=rep, axiom_closure=None), "F-RCP-AXIOM-CLOSURE-ABSENT")
    refused(
        kernel.judge("issue_receipt", fidelity=fid, replay={**rep, "target_hash": h("other")}, axiom_closure=clo),
        "F-RCP-IDENTIFIER-INEXACT",
    )
    refused(
        kernel.judge("issue_receipt", fidelity={**fid, "verdict": "Unchecked"}, replay=rep, axiom_closure=clo),
        "F-RCP-FIELD-ABSENT",
    )


@pytest.mark.requirement("GM-ART-037", "GM-ART-055", "GM-ART-054", "GM-ART-057")
def test_t_rcp_003_013_014_016(kernel: KernelProcess) -> None:
    use: dict[str, Any] = {
        "receipt_ref": "r",
        "world_ref": "w",
        "scope": {},
        "hypotheses": [],
        "fidelity_judgment_ref": "f",
        "dependency_closure_ref": "d",
        "intended_role": "lemma",
    }
    refused(
        kernel.judge("receipt_use", subject={k: v for k, v in use.items() if k != "intended_role"}),
        "F-RCP-USE-WITHOUT-BINDING",
    )
    ok(kernel.judge("receipt_use", subject=use))
    bundle: dict[str, Any] = {
        "theorem_card_ref": "c",
        "formal_task_ref": "t",
        "translation_witness_refs": [],
        "fidelity_judgment_refs": [],
        "receipt_refs": [],
    }
    refused(kernel.judge("evidence_bundle", subject=bundle, as_establishing=True), "F-PRM-VALIDITY-AS-PROMOTION")
    fr = {"receipt_ref": "r", "assessment_epoch": "e", "dependency_closure_ref": "d", "judge": "j"}
    refused(kernel.judge("freshness", subject=fr, self_asserted=True), "F-RCP-FIELD-ABSENT")
    refused(
        kernel.judge(
            "freshness", subject={k: v for k, v in fr.items() if k != "assessment_epoch"}, self_asserted=False
        ),
        "F-RCP-FIELD-ABSENT",
    )
    sb: dict[str, Any] = {"source": "S01", "edition": "1.0.0", "locator": "p. 7974", "hypotheses": [], "scope": {}}
    for f in sb:
        refused(
            kernel.judge("source_binding", subject={k: v for k, v in sb.items() if k != f}), "F-STS-E-WITHOUT-SOURCE"
        )


# ------------------------------------------------------------------------------------------------- Chapter 26
@pytest.mark.requirement("GM-ART-047")
def test_t_reg_006(kernel: KernelProcess) -> None:
    o = kernel.judge("authority_graph", edges=[["root:6", "gate"], ["gate", "store"], ["root:4", "gate"]])
    assert isinstance(o, outcome.Success)
    order = o.value["order"]
    assert order.index("root:6") < order.index("gate") < order.index("store")
    o = kernel.call(
        "judge", {"judgment": "authority_graph", "edges": [["a", "b"], ["b", "c"], ["c", "a"], ["root", "a"]]}
    )
    assert isinstance(o.outcome, outcome.Rejection)
    assert o.outcome.code == "F-REG-AUTHORITY-CYCLE"
    cyc = o.result["outcome"]["cycle"]
    assert set(cyc) == {"a", "b", "c"}


@pytest.mark.requirement("GM-KER-028", "GM-ART-048")
def test_t_inv_008(kernel: KernelProcess) -> None:
    edges = [["r2", "r1"], ["r3", "r2"], ["r4", "r1"], ["other", "x"]]
    o = kernel.judge("stale", edges=edges, seeds=["r1"])
    assert isinstance(o, outcome.Success)
    assert set(o.value["stale"]) == {"r1", "r2", "r3", "r4"}
    refused(kernel.judge("stale", edges=edges, seeds=["r1"], proposed=["r1", "r2", "r4"]), "F-REG-STALE-AS-INVALID")
    for revoked, superseded, state in ((False, False, "current"), (False, True, "stale"), (True, False, "quarantined")):
        o = kernel.judge("result_state", revoked=revoked, superseded=superseded)
        assert isinstance(o, outcome.Success)
        assert o.value == state


@pytest.mark.requirement(
    "GM-ART-042", "GM-ART-044", "GM-ART-043", "GM-ART-045", "GM-ART-046", "GM-ART-070", "GM-ART-071"
)
def test_t_reg_001_to_005_010_011(kernel: KernelProcess) -> None:
    m = {
        "manifest_id": "m",
        "registry_id": "r",
        "registry_kind": "source",
        "epoch_id": "e1",
        "predecessor_epoch_ref": "m0",
        "ordered_entry_refs": [],
        "schema_epoch_refs": [],
        "policy_ref": "p",
        "authority_identity": "a",
        "authority_epoch": "e1",
        "root_digest": h("root"),
        "delta_refs": [],
        "retraction_refs": [],
        "revocation_refs": [],
        "unresolved_conflicts": ["conflict:1"],
        "trace_header": trace_header(),
    }
    ok(kernel.judge("manifest", subject=m))
    for f in ("predecessor_epoch_ref", "revocation_refs", "unresolved_conflicts"):
        refused(kernel.judge("manifest", subject={k: v for k, v in m.items() if k != f}), "F-REG-MANIFEST-INCOMPLETE")
    refused(kernel.judge("resolve_conflict", judgment_ref=None), "F-REG-JUDGMENT-ABSENT")
    refused(
        kernel.judge(
            "delta",
            subject={"kind": "Supersession", "subject_ref": "s", "compatibility_judgment": "c", "revokes": True},
        ),
        "F-REG-REVOCATION-AS-SUPERSESSION",
    )
    refused(kernel.judge("delta", subject={"kind": "Revocation", "subject_ref": "s"}), "F-REG-JUDGMENT-ABSENT")
    refused(kernel.judge("depend_on", key="k", quarantined=["k"]), "F-REG-QUARANTINE-BYPASSED")
    c = {
        "closure_id": "c",
        "root_record_refs": ["r"],
        "registry_epoch_refs": [],
        "nodes": [],
        "typed_dependency_edges": [],
        "typed_provenance_edges": [],
        "source_snapshot_refs": [],
        "strongly_connected_components": [],
        "external_roots": [],
        "traversal_policy_ref": "p",
        "bounds_ref": "b",
        "unresolved_refs": ["x"],
        "cycle_disposition": "scc",
        "closure_digest": h("c"),
        "trace_header": trace_header(),
    }
    refused(
        kernel.judge("dependency_closure", subject=c, claimed_complete=True), "F-REG-CLOSURE-INCOMPLETE-AS-COMPLETE"
    )
    ok(kernel.judge("dependency_closure", subject=c, claimed_complete=False))
    refused(kernel.judge("snapshot_citation", subject={"epoch": "P11"}), "F-REG-SNAPSHOT-UNNAMED")
    ok(kernel.judge("snapshot_citation", subject={"epoch": "P11", "snapshot_digest": h("final")}))
    k: dict[str, Any] = {
        "opposition_kind": "negation",
        "common_world": "w",
        "hypotheses_compatible": True,
        "scope_intersection": [],
        "symbol_alignment": {},
    }
    refused(kernel.judge("contradiction", subject=k), "F-REG-CONTRADICTION-UNTYPED")
    ok(kernel.judge("contradiction", subject={**k, "scope_intersection": ["n=3"]}))


@pytest.mark.requirement("GM-ART-069")
def test_t_reg_009_merkle_lean_and_python_agree(kernel: KernelProcess) -> None:
    leaves = [f"event-{i}".encode() for i in range(13)]
    for n in (1, 2, 3, 7, 8, 13):
        rt = merkle.root(leaves[:n])
        for i in range(n):
            path = merkle.inclusion_proof(i, leaves[:n])
            assert merkle.verify_inclusion(leaves[i], i, n, path, rt)
            assert not merkle.verify_inclusion(leaves[i] + b"!", i, n, path, rt)
            if path:
                assert not merkle.verify_inclusion(leaves[i], i, n, [bytes(32), *path[1:]], rt)
            ok(
                kernel.judge(
                    "merkle_inclusion",
                    leaf_hex=leaves[i].hex(),
                    index=i,
                    size=n,
                    path=[p.hex() for p in path],
                    root=rt.hex(),
                )
            )
        for m in range(1, n + 1):
            pr = merkle.consistency_proof(m, leaves[:n])
            r1 = merkle.root(leaves[:m])
            assert merkle.verify_consistency(m, n, r1, rt, pr)
            if m < n:
                assert not merkle.verify_consistency(m, n, r1, bytes(32), pr)
            ok(
                kernel.judge(
                    "merkle_consistency",
                    first=m,
                    second=n,
                    first_root=r1.hex(),
                    second_root=rt.hex(),
                    proof=[p.hex() for p in pr],
                )
            )
    # a producer-supplied leaf digest in place of the canonical bytes is refused
    rt = merkle.root(leaves[:4])
    path = merkle.inclusion_proof(1, leaves[:4])
    refused(
        kernel.judge(
            "merkle_inclusion",
            leaf_hex=merkle.leaf_hash(leaves[1]).hex(),
            index=1,
            size=4,
            path=[p.hex() for p in path],
            root=rt.hex(),
        ),
        "F-REG-MERKLE-AS-VALIDATION",
    )
    refused(kernel.judge("merkle_reading", as_validation=True), "F-REG-MERKLE-AS-VALIDATION")


# ------------------------------------------------------------------------------------------- Campaign K1
COVER = [
    {"from": 1, "to": 2, "images": [2, 1, 0]},
    {"from": 2, "to": 3, "images": [1, 2, 0]},
    {"from": 1, "to": 3, "images": [1, 0, 2]},
]


@pytest.mark.requirement("GM-TOP-002", "GM-STS-009")
def test_k1_triangle(kernel: KernelProcess) -> None:
    o = kernel.judge("k1_face", cover=COVER, normal_forms=3, face=[1, 2, 3])
    assert isinstance(o, outcome.Success)
    assert o.value["verdict"] == "IncompatibleWithinProfile"
    assert o.value["ledger"] == "OBSTRUCTED"
    cx = o.value["counterexample"]
    assert cx["via_j"] != cx["direct"]
    o = kernel.judge("k1_face", cover=COVER, normal_forms=3, face=[3, 2, 1])
    assert isinstance(o, outcome.Success)
    assert o.value["verdict"] == "Incomplete"
    good = [
        {"from": 1, "to": 2, "images": [1, 2, 0]},
        {"from": 2, "to": 3, "images": [1, 2, 0]},
        {"from": 1, "to": 3, "images": [2, 0, 1]},
    ]
    o = kernel.judge("k1_face", cover=good, normal_forms=3, face=[1, 2, 3])
    assert isinstance(o, outcome.Success)
    assert o.value["verdict"] == "Compatible"


@pytest.mark.requirement("GM-MUE-001", "GM-TOP-002")
def test_k1_units(kernel: KernelProcess) -> None:
    a = {"num": 3, "den": 1, "unit": "W/m^2", "orientation": "outward", "notion": "boundary-flux"}
    b = {"num": -3, "den": 10, "unit": "mW/cm^2", "orientation": "inward", "notion": "boundary-flux"}
    o = kernel.judge("k1_flux", a=a, b=b, restriction_variance="contravariant", pushforward_variance="covariant")
    assert isinstance(o, outcome.Success)
    assert o.value == {"verdict": "Compatible"}
    o = kernel.judge(
        "k1_flux",
        a=a,
        b={k: v for k, v in b.items() if k != "orientation"},
        restriction_variance="contravariant",
        pushforward_variance="covariant",
    )
    assert isinstance(o, outcome.Success)
    assert o.value == {"verdict": "IllTypedComparison", "missing": "ORIENTATION"}
    o = kernel.judge(
        "k1_flux",
        a=a,
        b={**b, "notion": "volume-flux"},
        restriction_variance="contravariant",
        pushforward_variance="covariant",
    )
    assert isinstance(o, outcome.Success)
    assert o.value["missing"] == "NOTION"
    o = kernel.judge("k1_flux", a=a, b=b, restriction_variance="covariant", pushforward_variance="covariant")
    assert isinstance(o, outcome.Success)
    assert o.value["missing"] == "VARIANCE"
    o = kernel.judge(
        "k1_flux", a=a, b={**b, "num": 3}, restriction_variance="contravariant", pushforward_variance="covariant"
    )
    assert isinstance(o, outcome.Success)
    assert o.value["verdict"] == "Incompatible"


def test_seal_ids_idempotent() -> None:
    e = envelope()
    assert seal_ids(e) == e
