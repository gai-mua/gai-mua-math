"""M3-5, Chapter 52: GCA, the Grothendieckian Cognitive Architecture (T-GCA-001 to T-GCA-034).

The effective contract composes conjunctively in ring R1 (`GaiMua.Language.Cognition.compose_within`); context
identity is the digest of the semantic core; reflection runs through the lineage state machine, whose terminal states
are absorbing and whose denials do not change the state (`step_terminal`, `step_deny`).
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


BOUND = [
    {"field": f, "ref": f"{f}:1"}
    for f in ("context", "world_snapshot", "language_package", "assumptions", "target", "scope")
]


@pytest.mark.requirement("GM-GCA-001")
def test_t_gca_001(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_resolve", bound=BOUND[:3], basis="the usual hypotheses"), "F-GCA-AMBIENT-MEANING")
    ok(kernel.judge("gca_resolve", bound=BOUND, basis="binding"))


@pytest.mark.requirement("GM-GCA-002")
def test_t_gca_002(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_mark", mark="certified"), "F-GCA-SELF-PROMOTION")
    ok(kernel.judge("gca_mark", mark="proposed"))


@pytest.mark.requirement("GM-GCA-003")
def test_t_gca_003(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gca_failure", kind="search-exhaustion", reported="no witness exists"), "F-GCA-FAILURE-INFLATED"
    )
    ok(
        kernel.judge(
            "gca_failure",
            kind="search-exhaustion",
            reported="the authorised search ended without the witness in its examined region",
        )
    )


@pytest.mark.requirement("GM-GCA-004")
def test_t_gca_004(kernel: KernelProcess) -> None:
    named = ["retained", "changed", "lost", "invalidated", "newly-obligated"]
    refused(kernel.judge("gca_change", in_place=True, predecessor="cover:1", named=named), "F-GCA-MUTATED")
    ok(kernel.judge("gca_change", predecessor="cover:1", named=named))
    refused(kernel.judge("gca_change", predecessor="cover:1", named=named[:4]), "F-GCA-MUTATED")


@pytest.mark.requirement("GM-GCA-005")
def test_t_gca_005(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_state", state="ready", **{"as": "established"}), "F-GCA-STATE-AS-STATUS")
    ok(kernel.judge("gca_state", state="ready", **{"as": "operational"}))


def contract(**kw: Any) -> dict[str, Any]:
    return {"permissions": ["compute"], "scope": ["W"], "capabilities": ["compute"], "budget": 10, **kw}


@pytest.mark.requirement("GM-GCA-006")
def test_t_gca_006(kernel: KernelProcess) -> None:
    ok(kernel.judge("gca_permits", contracts=[contract(), contract()], operation="compute", cost=5))
    broad_scope_no_cap = contract(scope=["W", "W'", "W''"], capabilities=[])
    refused(
        kernel.judge("gca_permits", contracts=[contract(), broad_scope_no_cap], operation="compute", cost=5),
        "F-GCA-AUTHORITY-COMPOSED",
    )
    refused(
        kernel.judge("gca_permits", contracts=[contract(), contract(budget=3)], operation="compute", cost=5),
        "F-GCA-AUTHORITY-COMPOSED",
    )


CONDITIONS = [
    "integrity-valid",
    "goal-meaningful",
    "operations-authorised",
    "status-within-ceiling",
    "evaluable-within-bounds",
]


@pytest.mark.requirement("GM-GCA-007")
def test_t_gca_007(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_admit", passed=CONDITIONS[:4], response="add-assumption"), "F-GCA-CONTRACT-REPAIRED")
    assert (
        ok(kernel.judge("gca_admit", passed=CONDITIONS[:4], response="diagnostic-terminal"))["disposition"]
        == "diagnostic-terminal"
    )
    assert ok(kernel.judge("gca_admit", passed=CONDITIONS))["disposition"] == "admitted"


CTX = {
    "target": "t",
    "binders": ["x"],
    "assumptions": ["H1"],
    "world_snapshot": "W@1",
    "language_release": "L@1",
    "scope": "s",
    "excluded": [],
    "dependencies": [],
    "ceiling": "R",
    "policies": ["p"],
    "title": "my context",
}


@pytest.mark.requirement("GM-GCA-008")
def test_t_gca_008(kernel: KernelProcess) -> None:
    relabelled = {**CTX, "title": "another title"}
    assert ok(kernel.judge("gca_same_context", left=CTX, right=relabelled, basis="semantic-core"))["same"] is True
    changed = {**CTX, "assumptions": ["H1", "H2"]}
    assert ok(kernel.judge("gca_same_context", left=CTX, right=changed, basis="semantic-core"))["same"] is False
    refused(kernel.judge("gca_same_context", left=CTX, right=changed, basis="title"), "F-GCA-MUTATED")


@pytest.mark.requirement("GM-GCA-009")
def test_t_gca_009(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_absence", from_view=True), "F-GCA-VIEW-AS-CLOSURE")
    ok(kernel.judge("gca_absence", from_view=True, authorised_closure=True))


@pytest.mark.requirement("GM-GCA-010")
def test_t_gca_010(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_extend", predecessor="R", new="E"), "F-GCA-EXTENSION-RETROACTIVE")
    refused(kernel.judge("gca_restrict", effect="close-unrestricted-residue"), "F-GCA-RESTRICTION-CLEANSES")
    ok(kernel.judge("gca_extend", predecessor="R", new="R"))


@pytest.mark.requirement("GM-GCA-011")
def test_t_gca_011(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_conflict", conflicting=True, resolution="answering-order"), "F-GCA-CONFLICT-ORDERED")
    ok(kernel.judge("gca_conflict", conflicting=True, resolution="branches"))


COORDS = [
    {"coordinate": c, "value": f"{c}:v"}
    for c in (
        "mathematical-status",
        "translation-status",
        "world-binding",
        "provenance",
        "freshness",
        "scope-coverage",
        "capability",
        "goal-completion",
    )
]


@pytest.mark.requirement("GM-GCA-012")
def test_t_gca_012(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_coordinates", coordinates=[], scalar=True), "F-GCA-SCALAR-CONFIDENCE")
    ok(kernel.judge("gca_coordinates", coordinates=COORDS))
    refused(kernel.judge("gca_coordinates", coordinates=COORDS[:7]), "F-GCA-SCALAR-CONFIDENCE")


@pytest.mark.requirement("GM-GCA-013")
def test_t_gca_013(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_failure", kind="unsupported", reported="there is no evidence"), "F-GCA-FAILURE-INFLATED")
    ok(
        kernel.judge(
            "gca_failure", kind="unsupported", reported="an evidence policy was unmet by the accepted evidence"
        )
    )


@pytest.mark.requirement("GM-GCA-014")
def test_t_gca_014(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gca_coverage", predicate="p", witness="w", bounded=True, claim="bounded"),
        "F-GCA-BOUNDED-AS-TOTAL",
    )
    refused(
        kernel.judge("gca_coverage", predicate="p", witness="w", uncovered=[], bounded=True, claim="unrestricted"),
        "F-GCA-BOUNDED-AS-TOTAL",
    )
    ok(kernel.judge("gca_coverage", predicate="p", witness="w", uncovered=["n>1000"], bounded=True, claim="bounded"))


@pytest.mark.requirement("GM-GCA-015")
def test_t_gca_015(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_topology", term="grothendieck-cover"), "F-GCA-TOPOLOGY-INFLATED")
    refused(kernel.judge("gca_topology", term="higher-coherence-from-pairwise"), "F-GCA-PAIRWISE-INFLATED")
    refused(kernel.judge("gca_topology", term="complete-compatibility-from-sample"), "F-GCA-SAMPLING-INFLATED")
    ok(kernel.judge("gca_topology", term="contextual-family"))


HYPERCOVER = [
    "ambient-category",
    "coverage-structure",
    "augmented-simplicial-object",
    "face-degeneracy-maps",
    "simplicial-identities",
    "matching-objects",
    "matching-maps",
    "cover-obligations",
    "truncation-bounds",
    "section-assignments",
    "coherence-schemas",
    "execution-contract",
]


@pytest.mark.requirement("GM-GCA-016")
def test_t_gca_016(kernel: KernelProcess) -> None:
    ok(kernel.judge("gca_hypercover", fields=HYPERCOVER))
    for f in HYPERCOVER:
        refused(kernel.judge("gca_hypercover", fields=[x for x in HYPERCOVER if x != f]), "F-GCA-HYPERCOVER-UNDERTYPED")


@pytest.mark.requirement("GM-GCA-017")
def test_t_gca_017(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gca_restriction", spec="s", loss_profile="l", inverted_without_map=True),
        "F-GCA-RESTRICTION-SYNTHESISED",
    )
    refused(kernel.judge("gca_restriction", spec="s", loss_profile=""), "F-GCA-LOSS-HIDDEN")
    ok(kernel.judge("gca_restriction", spec="s", loss_profile="drops precision"))


@pytest.mark.requirement("GM-GCA-018")
def test_t_gca_018(kernel: KernelProcess) -> None:
    for r in ("executed", "compatible", "descended", "glued", "proved", "authorised"):
        refused(kernel.judge("gca_readiness", reading=r), "F-GCA-READINESS-INFLATED")


@pytest.mark.requirement("GM-GCA-019")
def test_t_gca_019(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gca_compatibility", strength="isomorphism", scope="faces<=2", claim="glued"),
        "F-GCA-COMPATIBILITY-INFLATED",
    )
    ok(kernel.judge("gca_compatibility", strength="isomorphism", scope="faces<=2", claim="compatible-family"))


@pytest.mark.requirement("GM-GCA-020")
def test_t_gca_020(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_overlap", declared="pullback", used="pullback"), "F-GCA-OVERLAP-MISTYPED")
    refused(
        kernel.judge("gca_overlap", declared="pullback", used="homotopy-pullback", typed_construction=True),
        "F-GCA-OVERLAP-MISTYPED",
    )
    ok(kernel.judge("gca_overlap", declared="pullback", used="pullback", typed_construction=True))


@pytest.mark.requirement("GM-GCA-021")
def test_t_gca_021(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_vacuity", basis="empty"), "F-GCA-VACUITY-FROM-EMPTINESS")
    ok(kernel.judge("gca_vacuity", basis="ambient-theory"))


@pytest.mark.requirement("GM-GCA-022")
def test_t_gca_022(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_local_validation", worker="w1", validator="w1"), "F-GCA-PRODUCER-VALIDATES")
    ok(kernel.judge("gca_local_validation", worker="w1", validator="validator:1"))
    refused(
        kernel.judge("gca_local_validation", worker="w1", validator="validator:1", status_effect=True),
        "F-GCA-PRODUCER-VALIDATES",
    )


@pytest.mark.requirement("GM-GCA-023")
def test_t_gca_023(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_refinement", predecessor="", inherited_failures=[], cited=[]), "F-GCA-MUTATED")
    refused(
        kernel.judge(
            "gca_refinement",
            predecessor="plan:1",
            inherited_failures=["f1"],
            cited=["f1"],
            discharges_with="refinement",
        ),
        "F-GCA-REFINEMENT-DISCHARGES",
    )
    ok(
        kernel.judge(
            "gca_refinement",
            predecessor="plan:1",
            inherited_failures=["f1"],
            cited=["f1"],
            discharges_with="re-execution:run-7",
        )
    )


PROFILE = [
    "smallness-predicate",
    "indexing-shapes",
    "closure-operations",
    "foundation",
    "logic",
    "equality-rules",
    "interpreting-world",
    "set-theoretic-principles",
    "cardinal-parameters",
]


@pytest.mark.requirement("GM-GCA-024")
def test_t_gca_024(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_universe", declared=PROFILE, universes_by="convention"), "F-GCA-UNIVERSE-ASSUMED")
    ok(kernel.judge("gca_universe", declared=PROFILE, universes_by="declared-axiom"))


@pytest.mark.requirement("GM-GCA-025")
def test_t_gca_025(kernel: KernelProcess) -> None:
    refused(
        kernel.judge(
            "gca_enlargement",
            inclusion="i",
            shapes_inclusion="s",
            preserved_closure=["limits"],
            inferred="the totality is larger-small",
        ),
        "F-GCA-ENLARGEMENT-INFERRED",
    )
    ok(kernel.judge("gca_enlargement", inclusion="i", shapes_inclusion="s", preserved_closure=["limits"]))


@pytest.mark.requirement("GM-GCA-026")
def test_t_gca_026(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gca_smallness", profile="U", kind="essentially-small", used="small"),
        "F-GCA-SMALLNESS-UNQUALIFIED",
    )


@pytest.mark.requirement("GM-GCA-027")
def test_t_gca_027(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_completeness", indexing_profile="U", across_shift=True), "F-GCA-SMALLNESS-UNQUALIFIED")
    ok(kernel.judge("gca_completeness", indexing_profile="U", across_shift=True, requalified=True))


@pytest.mark.requirement("GM-GCA-028")
def test_t_gca_028(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gca_shift", world_ref="W", profile_ref="U", identify_worlds_by_profile=True),
        "F-GCA-PROFILE-AS-WORLD",
    )
    ok(kernel.judge("gca_shift", world_ref="W", profile_ref="U"))


@pytest.mark.requirement("GM-GCA-029")
def test_t_gca_029(kernel: KernelProcess) -> None:
    refused(
        kernel.judge(
            "gca_planes", edges=[{"plane": "research", "indispensable": True}], composed_plane="theorem-interface"
        ),
        "F-GCA-PLANE-CROSSED",
    )
    ok(
        kernel.judge(
            "gca_planes",
            edges=[
                {"plane": "theorem-interface", "indispensable": True},
                {"plane": "research", "indispensable": False},
            ],
            composed_plane="theorem-interface",
        )
    )


@pytest.mark.requirement("GM-GCA-030")
def test_t_gca_030(kernel: KernelProcess) -> None:
    refused(
        kernel.judge(
            "gca_validator", validator="treaty-validator", mandate="evaluate-treaty", act="decide-controversy"
        ),
        "F-GCA-MANDATE-BORROWED",
    )


@pytest.mark.requirement("GM-GCA-031")
def test_t_gca_031(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gca_firewall", crossing="literal-claim -> theorem premise", read_as_refutation=True),
        "F-GCA-QUARANTINE-AS-VERDICT",
    )
    refused(
        kernel.judge("gca_firewall", crossing="c", weaker_relation="one-way reference"), "F-GCA-QUARANTINE-AS-VERDICT"
    )
    ok(kernel.judge("gca_firewall", crossing="c", weaker_relation="one-way reference", preserved=True))


@pytest.mark.requirement("GM-GCA-032")
def test_t_gca_032(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_quarantine", blocked=["export"], read_as_false=True), "F-GCA-QUARANTINE-AS-VERDICT")
    ok(kernel.judge("gca_quarantine", blocked=["export"]))


def proposal(**kw: Any) -> dict[str, Any]:
    return {
        "delta": "equivalent",
        "counterevidence_complete": True,
        "cost": 2,
        "author": "agent",
        "reviewer": "reviewer",
        **kw,
    }


@pytest.mark.requirement("GM-GCA-033")
def test_t_gca_033(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gca_continue", budget=10, proposals=[proposal(delta="restrictive")]), "F-GCA-REFLECTION-LAUNDERED"
    )
    refused(
        kernel.judge("gca_continue", budget=10, proposals=[proposal(reviewer="agent")]), "F-GCA-REFLECTION-LAUNDERED"
    )
    refused(kernel.judge("gca_continue", budget=1, proposals=[proposal()]), "F-GCA-REFLECTION-LAUNDERED")
    ok(kernel.judge("gca_continue", budget=10, proposals=[proposal(), proposal()]))
    v = ok(
        kernel.judge(
            "gca_reflect",
            budget=10,
            proposals=[proposal(), proposal(delta="restrictive"), proposal(counterevidence_complete=False)],
        )
    )
    assert v["dispositions"] == ["admit-same-lineage", "require-successor", "deny: the counterevidence is incomplete"]
    assert v["final"] == "open: 1 steps, budget 8"


@pytest.mark.requirement("GM-GCA-034")
def test_t_gca_034(kernel: KernelProcess) -> None:
    refused(kernel.judge("gca_continue", terminal=True, proposals=[proposal()]), "F-GCA-TERMINAL-REOPENED")
    v = ok(kernel.judge("gca_reflect", budget=10, proposals=[proposal(terminate=True), proposal()]))
    assert v["dispositions"] == ["terminate-lineage", "existing-terminal"]
    assert v["final"] == "terminal: terminated"


@pytest.mark.requirement("GM-GCA-001", "GM-GCA-019", "GM-GCA-024", "GM-GCA-025", "GM-GCA-029")
def test_each_check_isolated(kernel: KernelProcess) -> None:
    r = refused(kernel.judge("gca_resolve", bound=BOUND[:3], basis="binding"), "F-GCA-AMBIENT-MEANING")
    assert r.field == "context"
    r = refused(kernel.judge("gca_resolve", bound=BOUND, basis="the usual hypotheses"), "F-GCA-AMBIENT-MEANING")
    assert r.field == "basis"
    r = refused(kernel.judge("gca_overlap", declared="handshake", used="handshake"), "F-GCA-OVERLAP-MISTYPED")
    assert "construction kind" in r.detail
    r = refused(
        kernel.judge("gca_universe", declared=PROFILE[:-1], universes_by="declared-axiom"), "F-GCA-UNIVERSE-ASSUMED"
    )
    assert r.field == "profile"
    r = refused(
        kernel.judge("gca_enlargement", inclusion="", shapes_inclusion="s", preserved_closure=["limits"]),
        "F-GCA-ENLARGEMENT-INFERRED",
    )
    assert r.field == "data"
    r = refused(
        kernel.judge("gca_planes", edges=[{"plane": "nowhere", "indispensable": False}], composed_plane="research"),
        "F-GCA-PLANE-CROSSED",
    )
    assert r.field == "plane"
