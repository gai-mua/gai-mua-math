"""M3-4, Chapter 51: semantic grounding, reconstruction and fidelity (T-GRD-001 to T-GRD-026).

The target hash is the payload identity of the target record, computed by ring R1 (`GaiMua.Language.Grounding`);
weakenings are recognised on the structure of the statement; the satisfiability of propositional hypotheses is
certified by an assignment the checker verifies.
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


A, B = {"atom": 1}, {"atom": 2}
TARGET = {
    "statement": {"iff": [A, B]},
    "binders": ["x"],
    "hypotheses": [{"atom": 3}],
    "universes": ["u"],
    "scope": "all x",
}


def frozen(kernel: KernelProcess, t: dict[str, Any]) -> str:
    return ok(kernel.judge("grd_hash", target=t))["target_hash"]


@pytest.mark.requirement("GM-GML-094")
def test_t_grd_001(kernel: KernelProcess) -> None:
    h = frozen(kernel, TARGET)
    ok(kernel.judge("grd_target", frozen_hash=h, target=TARGET, candidate=TARGET))
    moved = {**TARGET, "scope": "some x"}
    refused(kernel.judge("grd_target", frozen_hash=h, target=moved, candidate=moved), "F-GRD-TARGET-DRIFT")


@pytest.mark.requirement("GM-GML-095")
def test_t_grd_002(kernel: KernelProcess) -> None:
    args = {
        "source_closure": ["src:1"],
        "records": [{"id": "t", "kind": "theory"}, {"id": "a", "kind": "axiom"}],
        "edges": [{"from": "t", "to": "a"}],
        "rank": [{"id": "t", "rank": 1}, {"id": "a", "rank": 0}],
    }
    ok(kernel.judge("grd_package", **args))
    refused(kernel.judge("grd_package", **args, embedded=True), "F-GRD-RECORDS-EMBEDDED")
    refused(
        kernel.judge("grd_package", **{**args, "edges": [{"from": "t", "to": "a"}, {"from": "a", "to": "t"}]}),
        "F-GRD-RECORDS-EMBEDDED",
    )


DECLS = [
    {"name": "target", "kind": "theorem", "uses": ["lemma"]},
    {"name": "lemma", "kind": "theorem", "uses": ["wrap"]},
    {"name": "wrap", "kind": "definition", "uses": ["gap"]},
    {"name": "gap", "kind": "admitted", "uses": []},
    {"name": "ax", "kind": "axiom", "uses": []},
]


@pytest.mark.requirement("GM-GML-096")
def test_t_grd_003(kernel: KernelProcess) -> None:
    r = refused(
        kernel.judge("grd_proof_complete", declarations=DECLS, roots=["target"], claimed_complete=True),
        "F-GRD-ADMITTED-STEP",
    )
    assert "gap" in r.detail
    ok(
        kernel.judge(
            "grd_proof_complete", declarations=DECLS, roots=["target"], claimed_complete=False, residuals=["gap"]
        )
    )
    clean = [{**d, "uses": []} if d["name"] == "wrap" else d for d in DECLS]
    ok(kernel.judge("grd_proof_complete", declarations=clean, roots=["target"], claimed_complete=True))


@pytest.mark.requirement("GM-GML-097")
def test_t_grd_004(kernel: KernelProcess) -> None:
    decls = [{"name": "target", "kind": "theorem", "uses": ["ax"]}, {"name": "ax", "kind": "axiom", "uses": []}]
    refused(kernel.judge("grd_axioms", declarations=decls, roots=["target"], requested=[]), "F-GRD-AXIOM-INJECTED")
    ok(kernel.judge("grd_axioms", declarations=decls, roots=["target"], requested=["ax"]))


@pytest.mark.requirement("GM-GML-098")
def test_t_grd_005(kernel: KernelProcess) -> None:
    refused(kernel.judge("grd_premise", supplied=True, quoted=True, marked="quoted"), "F-GRD-PREMISE-CONCEALED")
    ok(kernel.judge("grd_premise", supplied=True, marked="reconstructed"))
    refused(kernel.judge("grd_omit", reason="conventional"), "F-GRD-PREMISE-CONCEALED")


@pytest.mark.requirement("GM-GML-099")
def test_t_grd_006(kernel: KernelProcess) -> None:
    h = frozen(kernel, TARGET)
    one_way = {**TARGET, "statement": {"imp": [A, B]}}
    r = refused(kernel.judge("grd_target", frozen_hash=h, target=TARGET, candidate=one_way), "F-GRD-TARGET-WEAKENED")
    assert "one-direction" in r.detail
    tautology = {**TARGET, "statement": {"top": True}}
    refused(kernel.judge("grd_target", frozen_hash=h, target=TARGET, candidate=tautology), "F-GRD-TARGET-WEAKENED")
    unique = {**TARGET, "statement": {"ex!": ["x", "D", A]}}
    hu = frozen(kernel, unique)
    refused(
        kernel.judge(
            "grd_target", frozen_hash=hu, target=unique, candidate={**unique, "statement": {"ex": ["x", "D", A]}}
        ),
        "F-GRD-TARGET-WEAKENED",
    )
    finite = {**TARGET, "statement": {"all": ["x", "D", A]}}
    hf = frozen(kernel, finite)
    sample = {**finite, "statement": {"all": ["x", "D_finite", A]}}
    refused(kernel.judge("grd_target", frozen_hash=hf, target=finite, candidate=sample), "F-GRD-TARGET-WEAKENED")
    # a differently scoped candidate is a different target with its own analysis
    other = {**TARGET, "statement": {"iff": [A, {"atom": 4}]}}
    refused(kernel.judge("grd_target", frozen_hash=h, target=TARGET, candidate=other), "F-GRD-TARGET-DRIFT")
    ok(kernel.judge("grd_target", frozen_hash=frozen(kernel, other), target=other, candidate=other))


@pytest.mark.requirement("GM-GML-100")
def test_t_grd_007(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("grd_inverse", candidate="", obligations=[], basis="round-trip-on-examples"),
        "F-GRD-INVERSE-INFERRED",
    )
    ok(
        kernel.judge(
            "grd_inverse", candidate="g", obligations=["left-inverse", "right-inverse"], basis="explicit-candidate"
        )
    )


@pytest.mark.requirement("GM-GML-101")
def test_t_grd_008(kernel: KernelProcess) -> None:
    refused(kernel.judge("grd_witness", kind="search-result"), "F-GRD-WITNESS-FABRICATED")
    refused(kernel.judge("grd_witness", kind="commuting-marker", properties_checked=True), "F-GRD-WITNESS-FABRICATED")
    ok(kernel.judge("grd_witness", kind="constructed", properties_checked=True))


@pytest.mark.requirement("GM-GML-102")
def test_t_grd_009(kernel: KernelProcess) -> None:
    h = frozen(kernel, TARGET)
    other = frozen(kernel, {**TARGET, "statement": {"top": True}})
    refused(
        kernel.judge(
            "grd_placeholder", discharged_hash=other, target_hash=h, closure_clean=True, lineage_target=h, method="role"
        ),
        "F-GRD-PLACEHOLDER-TRUTH",
    )
    refused(
        kernel.judge(
            "grd_placeholder",
            discharged_hash=h,
            target_hash=h,
            closure_clean=True,
            lineage_target=h,
            method="token-list",
        ),
        "F-GRD-PLACEHOLDER-TRUTH",
    )
    ok(
        kernel.judge(
            "grd_placeholder", discharged_hash=h, target_hash=h, closure_clean=True, lineage_target=h, method="role"
        )
    )


@pytest.mark.requirement("GM-GML-103")
def test_t_grd_010(kernel: KernelProcess) -> None:
    contradictory = [A, {"not": A}]
    refused(kernel.judge("grd_satisfiable", hypotheses=contradictory), "F-GRD-VACUOUS-TARGET")
    for assignment in ([], [1]):
        refused(
            kernel.judge("grd_satisfiable", hypotheses=contradictory, assignment=assignment), "F-GRD-VACUOUS-TARGET"
        )
    ok(kernel.judge("grd_satisfiable", hypotheses=[A, {"imp": [A, B]}], assignment=[1, 2]))


RESIDUAL = {"id": "r1", "node": "lemma:3", "evidence": "trace:1", "reason": "missing bound", "next_actions": ["search"]}


@pytest.mark.requirement("GM-GML-104")
def test_t_grd_011(kernel: KernelProcess) -> None:
    ok(kernel.judge("grd_residual", residual=RESIDUAL))
    refused(kernel.judge("grd_residual", residual=RESIDUAL, taken_as_authorisation=True), "F-GRD-RESIDUAL-AUTHORISES")


@pytest.mark.requirement("GM-GML-105")
def test_t_grd_012(kernel: KernelProcess) -> None:
    ok(kernel.judge("grd_successor", old=["r1", "r2", "r3"], new=["r1", "r2", "r3"]))
    refused(kernel.judge("grd_successor", old=["r1", "r2", "r3"], new=["r1", "r2"]), "F-GRD-RESIDUAL-ERASED")
    ok(
        kernel.judge(
            "grd_successor", old=["r1", "r2", "r3"], new=["r1", "r2"], records=[{"residual": "r3", "kind": "close"}]
        )
    )


@pytest.mark.requirement("GM-GML-106")
def test_t_grd_013(kernel: KernelProcess) -> None:
    refused(kernel.judge("grd_candidates", count=2, output="consensus"), "F-GRD-CANDIDATES-BLENDED")
    ok(kernel.judge("grd_candidates", count=2, output="preserved-with-differences"))


@pytest.mark.requirement("GM-GML-107")
def test_t_grd_014(kernel: KernelProcess) -> None:
    refused(kernel.judge("grd_abstention", recorded_as="failure"), "F-GRD-ABSTENTION-AS-FAILURE")
    ok(kernel.judge("grd_abstention", recorded_as="success"))


@pytest.mark.requirement("GM-GML-108")
def test_t_grd_015(kernel: KernelProcess) -> None:
    refused(kernel.judge("grd_minimisation", kind="declaration", claimed="logical"), "F-GRD-MINIMISATION-UNQUALIFIED")
    refused(kernel.judge("grd_minimisation", kind="minimal", claimed="minimal"), "F-GRD-MINIMISATION-UNQUALIFIED")
    ok(kernel.judge("grd_minimisation", kind="declaration", claimed="declaration"))


@pytest.mark.requirement("GM-GML-109")
def test_t_grd_016(kernel: KernelProcess) -> None:
    refused(
        kernel.judge(
            "grd_independence", basis="absence-in-dependency-graph", object_theory="T", metatheory="M", receipts=["r"]
        ),
        "F-GRD-INDEPENDENCE-FROM-ABSENCE",
    )
    ok(kernel.judge("grd_independence", basis="model", object_theory="T", metatheory="ZFC", receipts=["model:1"]))


@pytest.mark.requirement("GM-GML-110")
def test_t_grd_017(kernel: KernelProcess) -> None:
    refused(kernel.judge("grd_trace", original_kept=False, derived_from="receipt:1"), "F-GRD-TRACE-REPLACES-RECEIPT")
    ok(kernel.judge("grd_trace", original_kept=True, derived_from="receipt:1"))


@pytest.mark.requirement("GM-GML-111")
def test_t_grd_018(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("grd_compatibility", direction="", profile_version="", dimensions=[], basis="version-ordering"),
        "F-GRD-COMPAT-INFERRED",
    )
    ok(
        kernel.judge(
            "grd_compatibility",
            direction="v2-reads-v1",
            profile_version="p:1",
            dimensions=["syntactic-acceptance", "semantic-preservation"],
            basis="profile",
        )
    )


@pytest.mark.requirement("GM-GML-112")
def test_t_grd_019(kernel: KernelProcess) -> None:
    refused(kernel.judge("grd_profile", in_place=True), "F-GRD-PROFILE-REVISED")
    refused(kernel.judge("grd_profile", activates=True), "F-GRD-PROFILE-REVISED")


@pytest.mark.requirement("GM-GML-113")
def test_t_grd_020(kernel: KernelProcess) -> None:
    refused(kernel.judge("grd_migration", **{"from": "v1", "to": "v2"}, trigger="lookup"), "F-GRD-MIGRATION-IMPLICIT")
    ok(kernel.judge("grd_migration", **{"from": "v1", "to": "v2"}, trigger="explicit-contract"))


COORDS = [
    {"coordinate": "source", "level": "exact"},
    {"coordinate": "target", "level": "exact"},
    {"coordinate": "foundation", "level": "partial"},
    {"coordinate": "status", "level": "exact"},
    {"coordinate": "provenance", "level": "unresolved"},
]


@pytest.mark.requirement("GM-GML-114")
def test_t_grd_021(kernel: KernelProcess) -> None:
    refused(kernel.judge("grd_grounding", coordinates=COORDS, reported="exact"), "F-GRD-FIDELITY-MAXIMISED")
    ok(kernel.judge("grd_grounding", coordinates=COORDS, reported="unresolved"))
    refused(kernel.judge("grd_grounding", coordinates=COORDS[:4], reported="partial"), "F-GRD-FIDELITY-MAXIMISED")


@pytest.mark.requirement("GM-GML-115")
def test_t_grd_022(kernel: KernelProcess) -> None:
    refused(kernel.judge("grd_record", claim="the-assertion-holds"), "F-GRD-RECORD-AS-TRUTH")
    refused(kernel.judge("grd_move", **{"from": "HoTT", "to": "ZFC"}), "F-GRD-FOUNDATION-ERASED")
    ok(kernel.judge("grd_move", **{"from": "HoTT", "to": "ZFC"}, tag_kept=True, bridge="bridge:1"))


@pytest.mark.requirement("GM-GML-116")
def test_t_grd_023(kernel: KernelProcess) -> None:
    refused(kernel.judge("grd_root", root="semantic-validator", act="amend-axiom"), "F-GRD-ROOT-RECONFIGURED")
    refused(kernel.judge("grd_root", root="proof-replay", act="repair-correspondence"), "F-GRD-ROOT-RECONFIGURED")
    ok(kernel.judge("grd_root", root="proof-replay", act="replay-proof"))


LAYERS = ["envelope-schema", "source", "resolution", "foundation", "semantic", "target", "dependency"]


@pytest.mark.requirement("GM-GML-117")
def test_t_grd_024(kernel: KernelProcess) -> None:
    report = [{"layer": la, "judgment": f"{la}: passed within scope"} for la in LAYERS]
    ok(kernel.judge("grd_layers", report=report))
    refused(kernel.judge("grd_layers", report=report, single=True), "F-GRD-LAYERS-COLLAPSED")
    refused(kernel.judge("grd_layers", report=[{"layer": "overall", "judgment": "pass"}]), "F-GRD-LAYERS-COLLAPSED")


@pytest.mark.requirement("GM-GML-118")
def test_t_grd_025(kernel: KernelProcess) -> None:
    refused(kernel.judge("grd_epistemic", input_status="research", output_status="proof"), "F-GRD-STATUS-LAUNDERED")
    refused(
        kernel.judge(
            "grd_epistemic", input_status="candidate", output_status="candidate", compatibility_from_layers=True
        ),
        "F-GRD-STATUS-LAUNDERED",
    )


@pytest.mark.requirement("GM-GML-119")
def test_t_grd_026(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("grd_attachment", producer="forge", assessor="reviewer", authorisation_effect=True),
        "F-GRD-SELF-ASSESSED",
    )
    refused(kernel.judge("grd_attachment", producer="forge", assessor="forge"), "F-GRD-SELF-ASSESSED")
    ok(kernel.judge("grd_attachment", producer="forge", assessor="reviewer"))


@pytest.mark.requirement("GM-GML-095", "GM-GML-096", "GM-GML-099", "GM-GML-103", "GM-GML-104")
def test_each_check_isolated(kernel: KernelProcess) -> None:
    args = {
        "source_closure": ["src:1"],
        "records": [{"id": "t", "kind": "theory"}, {"id": "a", "kind": "blob"}],
        "edges": [{"from": "t", "to": "a"}],
        "rank": [{"id": "t", "rank": 1}, {"id": "a", "rank": 0}],
    }
    r = refused(kernel.judge("grd_package", **args), "F-GRD-RECORDS-EMBEDDED")
    assert "theory, axiom, statement or derivation" in r.detail
    r = refused(
        kernel.judge("grd_proof_complete", declarations=DECLS, roots=["target"], claimed_complete=False, residuals=[]),
        "F-GRD-ADMITTED-STEP",
    )
    assert r.field == "residuals"
    r = refused(kernel.judge("grd_premise", supplied=False, alternatives=2), "F-GRD-PREMISE-CONCEALED")
    assert r.field == "alternatives"
    r = refused(kernel.judge("grd_residual", residual={**RESIDUAL, "next_actions": []}), "F-GRD-RESIDUAL-AUTHORISES")
    assert r.field == "residual"
    r = refused(
        kernel.judge(
            "grd_compatibility",
            direction="v2-reads-v1",
            profile_version="p:1",
            dimensions=["syntactic-acceptance"],
            basis="naming",
        ),
        "F-GRD-COMPAT-INFERRED",
    )
    assert r.field == "basis"


@pytest.mark.requirement("GM-GML-116")
def test_undeclared_root_refused(kernel: KernelProcess) -> None:
    refused(kernel.judge("grd_root", root="orchestrator", act="validate-semantics"), "F-GRD-ROOT-RECONFIGURED")
