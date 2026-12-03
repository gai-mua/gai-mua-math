"""M3-5, Chapter 53, the clauses beyond M2 (T-GDR-003, 004, 007, 009-014, 016-022, 026).

The required faces are derived from the cover policy by ring R1 (`GaiMua.Gdra.Campaign.manifest`), closure is decided
against them (`closure_sound`), and a repair chain is accepted only with a strictly decreasing measure, which bounds
its length (`chain_length_le`).
"""

from __future__ import annotations

from typing import Any

import pytest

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


@pytest.mark.requirement("GM-GDR-003")
def test_t_gdr_003(kernel: KernelProcess) -> None:
    refused(kernel.judge("gdr_signal", signal="similarity-score", used_to_discharge=True), "F-GDR-SCORE-DISCHARGES")
    assert ok(kernel.judge("gdr_signal", signal="similarity-score"))["recorded_as"] == "priority-signal"
    assert ok(kernel.judge("gdr_signal", signal="successful-rerun"))["recorded_as"] == "determinism-evidence"


@pytest.mark.requirement("GM-GDR-004")
def test_t_gdr_004(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gdr_memory", restrictions_checked=False, compatibility_checked=False, law_checked=False),
        "F-GDR-SHEAF-MEMORY-CLAIMED",
    )
    refused(kernel.judge("gdr_workflow", reading="proved-theorem"), "F-GDR-WORKFLOW-AS-PROOF")


@pytest.mark.requirement("GM-GDR-007")
def test_t_gdr_007(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gdr_capability", granted=["read:cover"], used="read:secrets", source="ambient"),
        "F-GDR-AMBIENT-CREDENTIAL",
    )
    ok(kernel.judge("gdr_capability", granted=["read:cover"], used="read:cover", source="assignment"))


@pytest.mark.requirement("GM-GDR-009")
def test_t_gdr_009(kernel: KernelProcess) -> None:
    refused(kernel.judge("gdr_coverage", basis="acyclic-task-graph"), "F-GDR-COVERAGE-FROM-GRAPH")


@pytest.mark.requirement("GM-GDR-010")
def test_t_gdr_010(kernel: KernelProcess) -> None:
    refused(kernel.judge("gdr_section_receipt", producer="worker:1", issuer="worker:1"), "F-GDR-SELF-RECEIPT")
    ok(kernel.judge("gdr_section_receipt", producer="worker:1", issuer="checker:1"))


@pytest.mark.requirement("GM-GDR-011")
def test_t_gdr_011(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gdr_stale", predicate=["dep:a@1"], current=["dep:a@1"], basis="interval"),
        "F-GDR-STALENESS-BY-CLOCK",
    )
    refused(
        kernel.judge("gdr_stale", predicate=["dep:a@1"], current=["dep:a@1"], basis="predicate"),
        "F-GDR-STALENESS-BY-CLOCK",
    )
    ok(kernel.judge("gdr_stale", predicate=["dep:a@1"], current=["dep:a@2"], basis="predicate"))


@pytest.mark.requirement("GM-GDR-012")
def test_t_gdr_012(kernel: KernelProcess) -> None:
    refused(
        kernel.judge(
            "gdr_accept_receipt",
            receipt_cover="cover:B",
            receipt_section="s:1",
            artifact_cover="cover:A",
            artifact_section="s:1",
        ),
        "F-GDR-RECEIPT-TRANSPLANT",
    )
    ok(
        kernel.judge(
            "gdr_accept_receipt",
            receipt_cover="cover:A",
            receipt_section="s:1",
            artifact_cover="cover:A",
            artifact_section="s:1",
        )
    )


MEMBERS = ["U1", "U2", "U3"]


@pytest.mark.requirement("GM-GDR-013")
def test_t_gdr_013(kernel: KernelProcess) -> None:
    faces = ok(kernel.judge("gdr_manifest", policy="pairs-and-triples", members=MEMBERS))["faces"]
    assert faces == [["U1", "U2"], ["U1", "U3"], ["U2", "U3"], ["U1", "U2", "U3"]]
    ok(
        kernel.judge(
            "gdr_check_manifest", policy="pairs-and-triples", members=MEMBERS, claimed=faces, basis="cover-policy"
        )
    )
    refused(
        kernel.judge(
            "gdr_check_manifest",
            policy="pairs-and-triples",
            members=MEMBERS,
            claimed=faces[:3],
            basis="receipts-present",
        ),
        "F-GDR-MANIFEST-FROM-RECEIPTS",
    )


@pytest.mark.requirement("GM-GDR-014")
def test_t_gdr_014(kernel: KernelProcess) -> None:
    present = [["U1", "U2"], ["U1", "U3"], ["U2", "U3"]]
    args = {"policy": "pairs-and-triples", "members": MEMBERS, "present": present}
    refused(kernel.judge("gdr_closure", **args), "F-GDR-FACE-PERCENTAGE")
    refused(kernel.judge("gdr_closure", **args, as_proportion=True), "F-GDR-FACE-PERCENTAGE")
    v = ok(kernel.judge("gdr_closure", **args, residue_permitted=True))
    assert v == {"closure": "partial", "residue": [["U1", "U2", "U3"]]}
    assert ok(kernel.judge("gdr_closure", **{**args, "policy": "pairs"}))["closure"] == "closed"


@pytest.mark.requirement("GM-GDR-016")
def test_t_gdr_016(kernel: KernelProcess) -> None:
    refused(kernel.judge("gdr_compare"), "F-GDR-UNITLESS-COMPARISON")
    refused(kernel.judge("gdr_compare", unit_left="m", unit_right="s"), "F-GDR-UNITLESS-COMPARISON")
    ok(kernel.judge("gdr_compare", unit_left="m", unit_right="m"))


@pytest.mark.requirement("GM-GDR-017")
def test_t_gdr_017(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gdr_repair", subject_digest="0" * 64, successor="campaign:2", edits_campaign=True),
        "F-GDR-REPAIR-IN-PLACE",
    )
    ok(kernel.judge("gdr_repair", subject_digest="0" * 64, successor="campaign:2"))


@pytest.mark.requirement("GM-GDR-018")
def test_t_gdr_018(kernel: KernelProcess) -> None:
    chain = [{"state": f"s{i}", "measure": m} for i, m in enumerate([5, 3, 2, 0])]
    refused(kernel.judge("gdr_chain", chain=chain, basis="retry-limit"), "F-GDR-RETRY-AS-TERMINATION")
    ok(kernel.judge("gdr_chain", chain=chain, basis="decreasing-measure"))
    flat = [{"state": "s0", "measure": 3}, {"state": "s1", "measure": 3}]
    refused(kernel.judge("gdr_chain", chain=flat, basis="decreasing-measure"), "F-GDR-RETRY-AS-TERMINATION")
    repeated = [{"state": "s0", "measure": 3}, {"state": "s0", "measure": 2}]
    refused(kernel.judge("gdr_chain", chain=repeated, basis="decreasing-measure"), "F-GDR-RETRY-AS-TERMINATION")


@pytest.mark.requirement("GM-GDR-019")
def test_t_gdr_019(kernel: KernelProcess) -> None:
    refused(kernel.judge("gdr_successor", changed=["cover"]), "F-GDR-AUTHORISATION-INHERITED")
    ok(kernel.judge("gdr_successor", changed=["cover"], reauthorised=True))
    refused(kernel.judge("gdr_successor", changed=[], compensation_erases=True), "F-GDR-COMPENSATION-ERASES")


BUNDLE = [
    {"field": f, "value": "none" if f in ("proof-status", "authority-effect") else f"{f}:1"}
    for f in ("cover", "sections", "face-receipts", "residuals", "requirements", "proof-status", "authority-effect")
]


@pytest.mark.requirement("GM-GDR-020")
def test_t_gdr_020(kernel: KernelProcess) -> None:
    ok(kernel.judge("gdr_bundle", fields=BUNDLE, presented_as="bundle"))
    r = refused(
        kernel.judge("gdr_bundle", fields=BUNDLE, presented_as="certification"), "F-GDR-BUNDLE-AS-CERTIFICATION"
    )
    assert r.field == "presentation"
    proved = [b if b["field"] != "proof-status" else {"field": "proof-status", "value": "proved"} for b in BUNDLE]
    refused(kernel.judge("gdr_bundle", fields=proved, presented_as="bundle"), "F-GDR-BUNDLE-AS-CERTIFICATION")


@pytest.mark.requirement("GM-GDR-021")
def test_t_gdr_021(kernel: KernelProcess) -> None:
    refused(kernel.judge("gdr_residuals"), "F-GDR-RESIDUAL-ABSENT")
    refused(kernel.judge("gdr_residuals", residuals=[]), "F-GDR-RESIDUAL-ABSENT")
    ok(kernel.judge("gdr_residuals", residuals=[], computation_receipt="receipt:empty-residual"))


@pytest.mark.requirement("GM-GDR-022")
def test_t_gdr_022(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gdr_requirements", sealed_by="assembler", assembler="assembler", sealed_before_verification=True),
        "F-GDR-SELF-REQUIREMENTS",
    )
    ok(
        kernel.judge(
            "gdr_requirements", sealed_by="policy-authority", assembler="assembler", sealed_before_verification=True
        )
    )


@pytest.mark.requirement("GM-GDR-026")
def test_t_gdr_026(kernel: KernelProcess) -> None:
    args = {"revocable": True, "replay_sensitive": True, "requirements": ["r1"], "epoch": "policy:3"}
    refused(kernel.judge("gdr_certification", **args, **{"as": "proof"}), "F-GDR-RECEIPT-ABBREVIATED")
    v = ok(kernel.judge("gdr_certification", **args, **{"as": "certification-receipt"}, checker_revoked=True))
    assert v["receipt"] == "historical; dependents stale"
    refused(
        kernel.judge("gdr_certification", **{**args, "revocable": False}, **{"as": "certification-receipt"}),
        "F-GDR-RECEIPT-ABBREVIATED",
    )


@pytest.mark.requirement("GM-GDR-009", "GM-GDR-014", "GM-GDR-020")
def test_each_check_isolated(kernel: KernelProcess) -> None:
    r = refused(
        kernel.judge("gdr_stale", predicate=["dep:a@1"], current=["dep:a@2"], basis="interval"),
        "F-GDR-STALENESS-BY-CLOCK",
    )
    assert r.field == "basis"
    present = [["U1", "U2"], ["U1", "U3"], ["U2", "U3"], ["U1", "U2", "U3"]]
    ok(kernel.judge("gdr_closure", policy="pairs-and-triples", members=MEMBERS, present=present))
    r = refused(
        kernel.judge("gdr_closure", policy="pairs-and-triples", members=MEMBERS, present=present, as_proportion=True),
        "F-GDR-FACE-PERCENTAGE",
    )
    assert r.field == "report"
    r = refused(kernel.judge("gdr_bundle", fields=BUNDLE[1:], presented_as="bundle"), "F-GDR-BUNDLE-AS-CERTIFICATION")
    assert r.field == "bundle"
