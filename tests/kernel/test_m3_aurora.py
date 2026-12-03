"""M3-6, Chapter 54 (T-AUR-001 to T-AUR-032): AURORA, the identity ladder, history and compression.

Every route is judged by ring R1 (`GaiMua.Language.Aurora`). The identity fixture is the worked example of §54.13: two
numerical routines that agree under one query, which inhabit observed agreement and no higher rung.
"""

from __future__ import annotations

from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean

OBS = {"query": "q1", "edition": "e1", "left_snapshot": "s1", "right_snapshot": "s2", "comparison_mode": "exact"}
LEDGER: dict[str, Any] = {
    "retained": ["answers_q1"],
    "lost": ["intermediate_events"],
    "unknown": ["branch_b"],
    "recoverable": [{"dimension": "events", "ref": "pred:1", "locator": "loc:7"}],
    "prohibited": [],
    "weakened": [1, 2],
    "omitted": ["dep:3"],
    "obligations": ["obl:1"],
    "forbidden": ["proof_dependency", "history_replacement"],
}


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


def identity(kernel: KernelProcess, rank: int, elims: list[str], **kw: Any) -> outcome.Outcome:
    kw.setdefault("consumer", "consumer:indexer")
    kw.setdefault("witness", OBS)
    return kernel.judge("aur_identity", requested_rank=[rank], eliminations=elims, **kw)


@pytest.mark.requirement("GM-AUR-001")
def test_t_aur_001(kernel: KernelProcess) -> None:
    assert ok(kernel.judge("aur_status", proof_status="none"))["proof_status"] == "none"
    refused(kernel.judge("aur_status"), "F-AUR-STATUS-NULLABLE")
    refused(kernel.judge("aur_status", proof_status="proved"), "F-AUR-STATUS-NULLABLE")
    refused(kernel.judge("aur_status", proof_status="none", enumeration=["none", "proved"]), "F-AUR-STATUS-NULLABLE")


@pytest.mark.requirement("GM-AUR-002")
def test_t_aur_002(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("aur_artefact", kind="parse", claimed="recorded"))
    assert v["establishes"] == "the input is recognised by the grammar"
    for kind in ("parse", "typed_expression", "presentation", "confidence"):
        r = refused(kernel.judge("aur_artefact", kind=kind, claimed="validated"), "F-AUR-PARSE-AS-VALIDATION")
        assert "establishes only" in r.detail


@pytest.mark.requirement("GM-AUR-003")
def test_t_aur_003(kernel: KernelProcess) -> None:
    refused(kernel.judge("aur_combine", authorities=[0] * 10 + [0], principal_checked=True), "F-AUR-AUTHORITY-COMPOSED")
    refused(kernel.judge("aur_combine", authorities=[2, 3], principal_checked=False), "F-AUR-AUTHORITY-COMPOSED")
    refused(kernel.judge("aur_combine", authorities=[3, 0], principal_checked=True), "F-AUR-AUTHORITY-COMPOSED")
    ok(kernel.judge("aur_combine", authorities=[2, 3], principal_checked=True))


@pytest.mark.requirement("GM-AUR-004")
def test_t_aur_004(kernel: KernelProcess) -> None:
    ok(kernel.judge("aur_read", source="external_receipt", effect="record_reference"))
    refused(kernel.judge("aur_read", source="external_receipt", effect="proof_decision"), "F-AUR-CEILING-TRANSFERRED")
    refused(
        kernel.judge("aur_read", source="published_theorem", effect="publish_by_analogy"), "F-AUR-CEILING-TRANSFERRED"
    )
    refused(kernel.judge("aur_read", source="active_world", effect="activate_successor"), "F-AUR-CEILING-TRANSFERRED")


@pytest.mark.requirement("GM-AUR-005")
def test_t_aur_005(kernel: KernelProcess) -> None:
    good = {
        "stage": "source_closed",
        "edition": "ed:7",
        "generated_provenance": True,
        "effect": "experimental_judgment",
    }
    ok(kernel.judge("aur_scope", **good))
    for bad in ({"edition": "latest"}, {"generated_provenance": False}, {"stage": "received"}, {"effect": "activate"}):
        refused(kernel.judge("aur_scope", **(good | bad)), "F-AUR-CLOSURE-SKIPPED")


@pytest.mark.requirement("GM-AUR-006")
def test_t_aur_006(kernel: KernelProcess) -> None:
    amb = {
        "kind": "ambiguous",
        "candidates": [{"tree": "t1", "span": "0:5"}, {"tree": "t2", "span": "0:5"}],
        "obligations": ["resolve precedence"],
    }
    ok(kernel.judge("aur_parse", parse=amb, reported_as="ambiguous"))
    refused(kernel.judge("aur_parse", parse=amb, selected="t1", reported_as="ambiguous"), "F-AUR-AMBIGUITY-RESOLVED")
    refused(kernel.judge("aur_parse", parse=amb, reported_as="failure"), "F-AUR-AMBIGUITY-RESOLVED")
    refused(
        kernel.judge("aur_parse", parse=amb | {"obligations": []}, reported_as="ambiguous"), "F-AUR-AMBIGUITY-RESOLVED"
    )


@pytest.mark.requirement("GM-AUR-007")
def test_t_aur_007(kernel: KernelProcess) -> None:
    ok(kernel.judge("aur_correct", in_place=False, predecessor="j:1", reason="receipt corrected"))
    refused(kernel.judge("aur_correct", in_place=True, predecessor="j:1", reason="fix"), "F-AUR-ARTIFACT-REWRITTEN")
    refused(kernel.judge("aur_correct", in_place=False, predecessor="j:1", reason=""), "F-AUR-ARTIFACT-REWRITTEN")


@pytest.mark.requirement("GM-AUR-008")
def test_t_aur_008(kernel: KernelProcess) -> None:
    ok(kernel.judge("aur_edition", sealed_edition="ed:1", current_edition="ed:1"))
    refused(kernel.judge("aur_edition", sealed_edition="ed:1", current_edition="ed:2"), "F-AUR-EDITION-RELABELLED")
    t = {"preserved": "constructors", "reflected": "none", "weakened": "conversion", "unknown": "meanings"}
    ok(kernel.judge("aur_edition", sealed_edition="ed:1", current_edition="ed:2", transport=t))


@pytest.mark.requirement("GM-AUR-009")
def test_t_aur_009(kernel: KernelProcess) -> None:
    acc = {"edition": "ed:1", "disposition": "accept", "trace": ["r1", "r2"], "obligations": ["o1"], "ceiling": 3}
    unk = {"edition": "ed:1", "disposition": "unknown", "obligations": ["o2"], "ceiling": 1}
    v = ok(kernel.judge("aur_compose", left=acc, right=unk, compatible=True))
    assert v["disposition"] == "unknown"
    assert v["obligations"] == ["o1", "o2"]
    assert v["ceiling"] == 1
    refused(
        kernel.judge("aur_compose", left=acc, right=unk | {"edition": "ed:2"}, compatible=True),
        "F-AUR-COMPOSITION-UPGRADED",
    )
    refused(
        kernel.judge("aur_compose", left=acc, right=acc, compatible=True, stronger_premise=True),
        "F-AUR-COMPOSITION-UPGRADED",
    )


@pytest.mark.requirement("GM-AUR-010")
def test_t_aur_010(kernel: KernelProcess) -> None:
    ok(kernel.judge("aur_lineage", generated=True, locator="S01:p9282", role="draft", role_matters=True))
    refused(
        kernel.judge("aur_lineage", generated=True, locator="", role="draft", role_matters=True), "F-AUR-LINEAGE-HIDDEN"
    )


@pytest.mark.requirement("GM-AUR-011")
def test_t_aur_011(kernel: KernelProcess) -> None:
    ok(kernel.judge("aur_discharge", closes_by="proof_receipt", evidence_type="proof_receipt"))
    for e in ("reformatting", "confidence", "agreement", "omission", "test_pass"):
        refused(kernel.judge("aur_discharge", closes_by="proof_receipt", evidence_type=e), "F-AUR-OBLIGATION-DROPPED")


@pytest.mark.requirement("GM-AUR-012")
def test_t_aur_012(kernel: KernelProcess) -> None:
    shown = ["edition", "experimental_status", "open_obligations", "authority_ceiling", "full_record_route"]
    ok(kernel.judge("aur_render", shown=shown, label="experimental acceptance"))
    refused(kernel.judge("aur_render", shown=shown, label="valid"), "F-AUR-RENDER-STRENGTHENED")
    refused(kernel.judge("aur_render", shown=shown[:2], label="experimental acceptance"), "F-AUR-RENDER-STRENGTHENED")


@pytest.mark.requirement("GM-AUR-013")
def test_t_aur_013(kernel: KernelProcess) -> None:
    ok(kernel.judge("aur_supersede", lineage=["refusal:1", "success:2"], refusal="refusal:1", successor_edge=True))
    refused(
        kernel.judge("aur_supersede", lineage=["success:2"], refusal="refusal:1", successor_edge=True),
        "F-AUR-HISTORY-SELECTIVE",
    )
    refused(
        kernel.judge("aur_supersede", lineage=["refusal:1", "success:2"], refusal="refusal:1"),
        "F-AUR-HISTORY-SELECTIVE",
    )


@pytest.mark.requirement("GM-AUR-014")
def test_t_aur_014(kernel: KernelProcess) -> None:
    ok(kernel.judge("aur_flag", flagged=["proof_receipt"]))
    refused(kernel.judge("aur_flag", flagged=["proof_receipt", "status_decision"]), "F-AUR-GENERIC-VALIDATED")
    refused(kernel.judge("aur_negative", basis="absent_from_view", conclusion="nonexistent"), "F-AUR-OPEN-WORLD-CLOSED")
    refused(kernel.judge("aur_negative", basis="bounded_failure", conclusion="underivable"), "F-AUR-OPEN-WORLD-CLOSED")
    ok(kernel.judge("aur_negative", basis="bounded_failure", conclusion="not_derived_within_budget"))


@pytest.mark.requirement("GM-AUR-015")
def test_t_aur_015(kernel: KernelProcess) -> None:
    w = {"level": 0, "laws": ["L"], "sources": ["S01:p9313"], "merge": "none"}
    ok(kernel.judge("aur_world", **w))
    refused(kernel.judge("aur_world", **(w | {"merge": "last_write"})), "F-AUR-BARE-OBJECT")
    ok(kernel.judge("aur_world", **(w | {"merge": "declared_import", "import_obligations": ["compat"]})))
    refused(kernel.judge("aur_world", laws=["L"], sources=["S"], merge="none"), "F-AUR-BARE-OBJECT")


@pytest.mark.requirement("GM-AUR-016")
def test_t_aur_016(kernel: KernelProcess) -> None:
    ok(kernel.judge("aur_manifest", world="w:1", species="s:1", operations=["observe"]))
    refused(kernel.judge("aur_manifest", world="", species="", operations=[]), "F-AUR-BARE-OBJECT")


@pytest.mark.requirement("GM-AUR-017")
def test_t_aur_017(kernel: KernelProcess) -> None:
    ts = [{"source": "a", "target": "b", "predicate": "P", "edition": "e", "history": "h"}]
    ok(kernel.judge("aur_transport", transports=ts, source="a", target="b", predicate="P"))
    refused(
        kernel.judge("aur_transport", transports=ts, source="b", target="a", predicate="P"), "F-AUR-TRANSPORT-REVERSED"
    )
    refused(
        kernel.judge("aur_transport", transports=ts, source="a", target="b", predicate="Q"), "F-AUR-TRANSPORT-REVERSED"
    )


@pytest.mark.requirement("GM-AUR-018")
def test_t_aur_018(kernel: KernelProcess) -> None:
    ok(kernel.judge("aur_receipt", record="receipt", checker="lean", subject="thm", environment="env:1"))
    refused(kernel.judge("aur_receipt", record="declaration", claim="thm holds"), "F-AUR-DECLARATION-AS-RECEIPT")
    refused(kernel.judge("aur_receipt", record="proposition", claim="thm"), "F-AUR-DECLARATION-AS-RECEIPT")


@pytest.mark.requirement("GM-AUR-019")
def test_t_aur_019(kernel: KernelProcess) -> None:
    cs = [{"id": f"c{i}", "distinguishing": f"d{i}"} for i in range(3)]
    ok(kernel.judge("aur_reconstruct", candidates=cs, equivalence="iso"))
    refused(
        kernel.judge("aur_reconstruct", candidates=cs, equivalence="iso", selected="c0"), "F-AUR-CANDIDATE-SELECTED"
    )
    refused(kernel.judge("aur_reconstruct", candidates=cs, equivalence=""), "F-AUR-CANDIDATE-SELECTED")
    ok(kernel.judge("aur_reconstruct", candidates=cs, equivalence="iso", selected="c0", selection_authority=True))


@pytest.mark.requirement("GM-AUR-020")
def test_t_aur_020(kernel: KernelProcess) -> None:
    refused(kernel.judge("aur_descent", checked="cocycle", reported="effective"), "F-AUR-COMPATIBILITY-AS-EFFECTIVITY")
    ok(kernel.judge("aur_descent", checked="cocycle", reported="compatible"))
    refused(
        kernel.judge("aur_alien", crosses_boundary=True, bridge=["source_world"]), "F-AUR-COMPATIBILITY-AS-EFFECTIVITY"
    )
    bridge = ["source_world", "target_world", "source_subject", "target_subject", "direction"]
    ok(kernel.judge("aur_alien", crosses_boundary=True, bridge=bridge))


@pytest.mark.requirement("GM-AUR-021", "GM-AUR-025")
def test_t_aur_021(kernel: KernelProcess) -> None:
    # §54.13: observed agreement is witnessed and licenses replay of that answer only
    v = ok(identity(kernel, 0, ["replay_answer"]))
    assert (v["rank"], v["permitted_eliminations"], v["proof_status"]) == ("I0", ["replay_answer"], "none")
    refused(identity(kernel, 0, []), "F-AUR-USE-UNDECLARED")
    refused(identity(kernel, 0, ["replay_answer"], consumer=""), "F-AUR-USE-UNDECLARED")
    refused(
        kernel.judge("aur_identity", requested_rank=[0, 4], eliminations=["replay_answer"], consumer="c", witness=OBS),
        "F-AUR-USE-UNDECLARED",
    )
    # every higher rung is refused, naming the missing coordinate
    for rank, elim in (
        (1, "byte_interchange"),
        (2, "shared_lineage"),
        (3, "view_for_named_queries"),
        (4, "invariant_substitution"),
        (5, "type_substitution"),
    ):
        r = refused(identity(kernel, rank, [elim]), "F-AUR-REFUSAL-AS-INEQUALITY")
        assert f"I{rank} not obtained" in r.detail
    # what the agreement does not license
    for elim in ("proof_dependency", "source_suppression", "byte_interchange", "shared_lineage"):
        refused(identity(kernel, 0, [elim]), "F-AUR-REFUSAL-AS-INEQUALITY")


@pytest.mark.requirement("GM-AUR-022")
def test_t_aur_022(kernel: KernelProcess) -> None:
    refused(kernel.judge("aur_retag", **{"from": 4, "to": 5}), "F-AUR-RUNG-PROJECTED")
    ok(kernel.judge("aur_retag", **{"from": 4, "to": 4}))
    # an equivalence witness does not form a conversion witness
    eqw = {"relation": "R", "relation_edition": "e", "preserved_invariants": "inv"}
    ok(identity(kernel, 4, ["invariant_substitution"], witness=eqw))
    refused(identity(kernel, 5, ["type_substitution"], witness=eqw), "F-AUR-REFUSAL-AS-INEQUALITY")


@pytest.mark.requirement("GM-AUR-023")
def test_t_aur_023(kernel: KernelProcess) -> None:
    base = {"requested_rank": [0], "eliminations": ["replay_answer"], "issued_for": "consumer:indexer", "witness": OBS}
    ok(kernel.judge("aur_use", consumer="consumer:indexer", **base))
    refused(kernel.judge("aur_use", consumer="service:proof", **base), "F-AUR-CONSUMER-ESCALATED")
    ok(
        kernel.judge(
            "aur_use", consumer="service:proof", delegation=["eliminations", "snapshots", "expirations"], **base
        )
    )


@pytest.mark.requirement("GM-AUR-024")
def test_t_aur_024(kernel: KernelProcess) -> None:
    args = {
        "left_rank": 0,
        "right_rank": 4,
        "left_eliminations": ["replay_answer"],
        "right_eliminations": ["replay_answer", "invariant_substitution"],
    }
    refused(kernel.judge("aur_mixed", as_boolean=True, **args), "F-AUR-MIXED-COERCED")
    v = ok(kernel.judge("aur_mixed", **args))
    assert (v["rank"], v["permitted_eliminations"]) == ("I0", ["replay_answer"])


@pytest.mark.requirement("GM-AUR-025")
def test_t_aur_025(kernel: KernelProcess) -> None:
    o = identity(kernel, 4, ["invariant_substitution"])
    assert isinstance(o, outcome.Rejection)
    assert o.field == "relation"
    ok(
        kernel.judge(
            "aur_refusal", rank=4, missing="relation", closing="a declared relation", read_as="authority_not_obtained"
        )
    )
    refused(
        kernel.judge("aur_refusal", rank=4, missing="relation", closing="a declared relation", read_as="unequal"),
        "F-AUR-REFUSAL-AS-INEQUALITY",
    )
    refused(
        kernel.judge("aur_refusal", rank=4, missing="", closing="", read_as="authority_not_obtained"),
        "F-AUR-REFUSAL-AS-INEQUALITY",
    )


@pytest.mark.requirement("GM-AUR-026")
def test_t_aur_026(kernel: KernelProcess) -> None:
    ok(kernel.judge("aur_ledger", label="ledger", ledger=LEDGER))
    refused(kernel.judge("aur_ledger", label="lossless"), "F-AUR-LOSS-BINARY")
    refused(kernel.judge("aur_ledger", label="ledger"), "F-AUR-LOSS-BINARY")
    refused(kernel.judge("aur_ledger", label="ledger", ledger=LEDGER | {"forbidden": []}), "F-AUR-LOSS-BINARY")
    ok(kernel.judge("aur_view", ledger=LEDGER, use="search_index"))
    refused(kernel.judge("aur_view", ledger=LEDGER, use="proof_dependency"), "F-AUR-VIEW-AS-SOURCE")


@pytest.mark.requirement("GM-AUR-027")
def test_t_aur_027(kernel: KernelProcess) -> None:
    ok(kernel.judge("aur_claim", established="named_queries", inferred="named_queries"))
    refused(kernel.judge("aur_claim", established="named_queries", inferred="reversibility"), "F-AUR-VIEW-AS-SOURCE")
    refused(kernel.judge("aur_claim", established="reversibility", inferred="derivability"), "F-AUR-VIEW-AS-SOURCE")


@pytest.mark.requirement("GM-AUR-028")
def test_t_aur_028(kernel: KernelProcess) -> None:
    ok(
        kernel.judge(
            "aur_collapse", derived=False, missing=["equivalence receipt"], reported_as="no_derivation_in_registry"
        )
    )
    refused(
        kernel.judge(
            "aur_collapse", derived=False, missing=["equivalence receipt"], reported_as="no_derivation_exists"
        ),
        "F-AUR-COLLAPSE-AS-THEOREM",
    )
    refused(
        kernel.judge("aur_collapse", derived=False, missing=[], reported_as="no_derivation_in_registry"),
        "F-AUR-COLLAPSE-AS-THEOREM",
    )


@pytest.mark.requirement("GM-AUR-029")
def test_t_aur_029(kernel: KernelProcess) -> None:
    ok(
        kernel.judge(
            "aur_histories", histories=[{"kind": "authority", "events": ["a1"]}, {"kind": "authority", "events": []}]
        )
    )
    refused(
        kernel.judge(
            "aur_histories", histories=[{"kind": k, "events": []} for k in ("observation", "authority", "payload")]
        ),
        "F-AUR-HISTORIES-MERGED",
    )


@pytest.mark.requirement("GM-AUR-030")
def test_t_aur_030(kernel: KernelProcess) -> None:
    ok(kernel.judge("aur_noncollapse", cited_as="enforcement_policy"))
    r = refused(kernel.judge("aur_noncollapse", cited_as="theorem"), "F-AUR-NONCOLLAPSE-AS-THEOREM")
    assert "enforcement policy" in r.detail


@pytest.mark.requirement("GM-AUR-031")
def test_t_aur_031(kernel: KernelProcess) -> None:
    ok(kernel.judge("aur_decidable", fragment="definitional_equality", procedure="GaiMua.K0.defEqNf"))
    refused(kernel.judge("aur_decidable", fragment="proof_search", procedure="search"), "F-AUR-NONCOLLAPSE-AS-THEOREM")
    refused(
        kernel.judge("aur_decidable", fragment="definitional_equality", procedure=""), "F-AUR-NONCOLLAPSE-AS-THEOREM"
    )


@pytest.mark.requirement("GM-AUR-032")
def test_t_aur_032(kernel: KernelProcess) -> None:
    ok(kernel.judge("aur_replay", cited_as="trace_reproducibility"))
    refused(kernel.judge("aur_replay", cited_as="rule_table_validity"), "F-AUR-NONCOLLAPSE-AS-THEOREM")


@pytest.mark.requirement("GM-AUR-009", "GM-AUR-011", "GM-AUR-018", "GM-AUR-026")
def test_each_check_isolated(kernel: KernelProcess) -> None:
    acc = {"disposition": "accept", "trace": ["r1"]}
    unk = {"disposition": "unknown"}
    refused(kernel.judge("aur_compose_report", left=acc, right=unk, reported="accept"), "F-AUR-COMPOSITION-UPGRADED")
    ok(kernel.judge("aur_compose_report", left=acc, right=unk, reported="unknown"))
    ok(kernel.judge("aur_compose_report", left=acc, right=acc, reported="accept"))
    r = refused(
        kernel.judge("aur_discharge", closes_by="confidence", evidence_type="confidence"), "F-AUR-OBLIGATION-DROPPED"
    )
    assert r.field == "closes_by"
    refused(
        kernel.judge("aur_receipt", record="receipt", checker="", subject="thm", environment="env:1"),
        "F-AUR-DECLARATION-AS-RECEIPT",
    )
    r = refused(kernel.judge("aur_ledger", label="lossy", ledger=LEDGER), "F-AUR-LOSS-BINARY")
    assert r.field == "label"
    bad = LEDGER | {"recoverable": [{"dimension": "events", "ref": "", "locator": "loc:7"}]}
    r = refused(kernel.judge("aur_ledger", label="ledger", ledger=bad), "F-AUR-LOSS-BINARY")
    assert r.field == "recoverable"
