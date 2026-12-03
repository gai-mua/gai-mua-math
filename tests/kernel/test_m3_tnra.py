"""M3-2, Chapter 45: TNRA, reasoning inside admitted worlds (T-TNR-001 to T-TNR-029).

The two attempts of §45.12 are the fixture of the gluing invariants: attempt 1 on a cover U of four charts (one
section rejected, one overlap not materialised, an obstruction recorded); attempt 2 on a refinement, which glues.
Each overstatement §45.6 forbids is constructed and refused with its clause named.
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


@pytest.mark.requirement("GM-TRE-021")
def test_t_tnr_001(kernel: KernelProcess) -> None:
    for a in ("alter-target", "establish-world", "issue-proof-authority", "promote-status"):
        refused(kernel.judge("tnr_act", act=a), "F-TNR-OVERREACH")
    for a in ("compile", "route", "execute", "check", "report"):
        ok(kernel.judge("tnr_act", act=a))


TASK = {"quantifiers": ["forall x"], "hypotheses": ["H1", "H2"], "relation": "isomorphism", "ambiguous": False}


@pytest.mark.requirement("GM-TRE-022")
def test_t_tnr_002(kernel: KernelProcess) -> None:
    ok(kernel.judge("tnr_compile", request=TASK, compiled=TASK))
    cases = {
        "unresolved-ambiguity": {**TASK, "ambiguous": True},
        "changed-quantification": {**TASK, "quantifiers": ["exists x"]},
        "omitted-hypotheses": {**TASK, "hypotheses": ["H1"]},
        "changed-relation-strength": {**TASK, "relation": "equality"},
        "unapproved-approximation": {**TASK, "approximation": "float64"},
    }
    for condition, compiled in cases.items():
        r = refused(kernel.judge("tnr_compile", request=TASK, compiled=compiled), "F-TNR-COMPILE-AMBIGUOUS")
        assert r.field == condition
    ok(kernel.judge("tnr_compile", request=TASK, compiled={**TASK, "approximation": "interval"}, approved=["interval"]))


@pytest.mark.requirement("GM-TRE-023")
def test_t_tnr_003(kernel: KernelProcess) -> None:
    for a in ("execution", "checking", "status", "publication"):
        refused(kernel.judge("tnr_envelope", authority=a), "F-TNR-ENVELOPE-AUTHORITY")


@pytest.mark.requirement("GM-TRE-024")
def test_t_tnr_004(kernel: KernelProcess) -> None:
    args = {"issued_capabilities": ["execute", "check"], "issued_budget": 100}
    refused(kernel.judge("tnr_assign", **args, capabilities=["execute"], budget=150), "F-TNR-BUDGET-BROADENED")
    refused(
        kernel.judge("tnr_assign", **args, capabilities=["execute", "publish"], budget=50), "F-TNR-BUDGET-BROADENED"
    )
    ok(kernel.judge("tnr_assign", **args, capabilities=["execute"], budget=50))


@pytest.mark.requirement("GM-TRE-025")
def test_t_tnr_005(kernel: KernelProcess) -> None:
    refused(
        kernel.judge(
            "tnr_independence",
            producer={"id": "solver:z3", "version": "1"},
            checker={"id": "solver:z3", "version": "2"},
        ),
        "F-TNR-INDEPENDENCE-BY-IDENTITY",
    )
    ok(
        kernel.judge(
            "tnr_independence",
            producer={"id": "solver:z3", "version": "1"},
            checker={"id": "lean-kernel", "version": "1"},
        )
    )


def plan(*kinds: str) -> dict[str, Any]:
    nodes = [{"id": i, "kind": k} for i, k in enumerate(kinds)]
    return {"nodes": nodes, "edges": [[i, i + 1] for i in range(len(kinds) - 1)], "inputs": []}


@pytest.mark.requirement("GM-TRE-026")
def test_t_tnr_006(kernel: KernelProcess) -> None:
    ok(kernel.judge("tnr_plan", plan=plan("compile", "route", "execute", "check", "disposition", "transport")))
    refused(
        kernel.judge("tnr_plan", plan=plan("compile", "execute", "transport", "check", "disposition")),
        "F-TNR-ORDER-VIOLATED",
    )
    refused(kernel.judge("tnr_plan", plan=plan("compile", "execute", "disposition")), "F-TNR-ORDER-VIOLATED")
    p = plan("compile", "execute", "check", "disposition", "transport")
    refused(kernel.judge("tnr_plan", plan={**p, "inputs": [{"node": 4, "tag": "PARTIAL"}]}), "F-TNR-ORDER-VIOLATED")
    ok(kernel.judge("tnr_plan", plan={**p, "inputs": [{"node": 4, "tag": "COMPUTED_INPUT_ONLY"}]}))


FIELDS = {
    "target": "t",
    "assumptions": "a",
    "world": "W",
    "relation": "iso",
    "scope": "s",
    "route": "r",
    "materialisation": "m",
    "checks": "c",
    "policy": "p",
}


@pytest.mark.requirement("GM-TRE-027")
def test_t_tnr_007(kernel: KernelProcess) -> None:
    assert ok(kernel.judge("tnr_attempt", previous=FIELDS, next=FIELDS, as_retry=True))["classification"] == "Retry"
    for f in FIELDS:
        changed = {**FIELDS, f: "changed"}
        refused(kernel.judge("tnr_attempt", previous=FIELDS, next=changed, as_retry=True), "F-TNR-CHANGE-AS-RETRY")
        v = ok(kernel.judge("tnr_attempt", previous=FIELDS, next=changed))
        assert v["classification"] == "NewAttempt"


# §45.12, attempt 1: cover U of four charts; the fourth section rejected; one overlap not materialised.
ATTEMPT1 = {
    "charts": ["c1", "c2", "c3", "c4"],
    "rejected": ["c4"],
    "summary_rejected": ["c4"],
    "unmaterialised": ["c2∩c3"],
    "compared_all": False,
    "horizon": 3,
    "obstructions": ["obs:U/c2∩c3"],
    "constructor": "TNRA:glue-1",
    "reproduction": "replay:attempt-1",
    "cover": "U",
}
ATTEMPT2 = {
    **ATTEMPT1,
    "rejected": [],
    "summary_rejected": [],
    "unmaterialised": [],
    "compared_all": True,
    "cover": "U'",
}


def assess(kernel: KernelProcess, attempt: dict[str, Any], **claim: Any) -> outcome.Outcome:
    return kernel.judge("tnr_assess", attempt=attempt, claim=claim)


@pytest.mark.requirement("GM-TRE-028")
def test_t_tnr_008(kernel: KernelProcess) -> None:
    r = refused(assess(kernel, ATTEMPT1, claim="cover-effective"), "F-TNR-EFFECTIVITY-ASSERTED")
    assert r.field == "GM-TRE-028"


@pytest.mark.requirement("GM-TRE-029")
def test_t_tnr_009(kernel: KernelProcess) -> None:
    ok(assess(kernel, ATTEMPT1, claim="summary-omits", section="c4"))
    r = refused(
        assess(kernel, {**ATTEMPT1, "summary_rejected": []}, claim="summary-omits", section="c4"),
        "F-TNR-SECTION-DISAPPEARED",
    )
    assert r.field == "GM-TRE-029"


@pytest.mark.requirement("GM-TRE-030")
def test_t_tnr_010(kernel: KernelProcess) -> None:
    refused(assess(kernel, ATTEMPT1, claim="unmaterialised-empty", overlap="c2∩c3"), "F-TNR-UNMATERIALISED-AS-EMPTY")
    ok(assess(kernel, ATTEMPT2, claim="unmaterialised-empty", overlap="c2∩c3"))


@pytest.mark.requirement("GM-TRE-031")
def test_t_tnr_011(kernel: KernelProcess) -> None:
    refused(assess(kernel, ATTEMPT1, claim="restriction-mutates"), "F-TNR-SOURCE-MUTATED")


@pytest.mark.requirement("GM-TRE-032")
def test_t_tnr_012(kernel: KernelProcess) -> None:
    ok(assess(kernel, ATTEMPT1, claim="verified-beyond", horizon=3))
    refused(assess(kernel, ATTEMPT1, claim="verified-beyond", horizon=4), "F-TNR-HORIZON-EXCEEDED")


@pytest.mark.requirement("GM-TRE-033")
def test_t_tnr_013(kernel: KernelProcess) -> None:
    refused(assess(kernel, ATTEMPT1, claim="obstructions-after", later=[]), "F-TNR-OBSTRUCTION-OVERWRITTEN")
    ok(assess(kernel, ATTEMPT1, claim="obstructions-after", later=["obs:U/c2∩c3", "success:U'"]))


@pytest.mark.requirement("GM-TRE-034")
def test_t_tnr_014(kernel: KernelProcess) -> None:
    refused(assess(kernel, ATTEMPT2, claim="package-global"), "F-TNR-PACKAGE-AS-GLOBAL")


@pytest.mark.requirement("GM-TRE-035")
def test_t_tnr_015(kernel: KernelProcess) -> None:
    refused(assess(kernel, ATTEMPT1, claim="failure-nonexistence"), "F-TNR-FAILURE-AS-NONEXISTENCE")


@pytest.mark.requirement("GM-TRE-036")
def test_t_tnr_016(kernel: KernelProcess) -> None:
    refused(assess(kernel, ATTEMPT1, claim="certified"), "F-TNR-UNCERTIFIED-CONSTRUCTION")
    ok(assess(kernel, ATTEMPT2, claim="certified"))


@pytest.mark.requirement("GM-TRE-037")
def test_t_tnr_017(kernel: KernelProcess) -> None:
    refused(assess(kernel, ATTEMPT1, claim="approved-by", approver="TNRA:glue-1"), "F-TNR-SELF-APPROVED")
    ok(assess(kernel, ATTEMPT1, claim="approved-by", approver="descent-checker"))


@pytest.mark.requirement("GM-TRE-038")
def test_t_tnr_018(kernel: KernelProcess) -> None:
    refused(assess(kernel, ATTEMPT1, claim="certificate-beyond", horizon=5), "F-TNR-HORIZON-EXCEEDED")


@pytest.mark.requirement("GM-TRE-039")
def test_t_tnr_019(kernel: KernelProcess) -> None:
    refused(assess(kernel, ATTEMPT2, claim="from-display-text"), "F-TNR-DISPLAY-TEXT")


@pytest.mark.requirement("GM-TRE-040")
def test_t_tnr_020(kernel: KernelProcess) -> None:
    ok(assess(kernel, ATTEMPT1, claim="reproducible"))
    refused(assess(kernel, {**ATTEMPT1, "reproduction": ""}, claim="reproducible"), "F-TNR-ATTEMPT-UNREPRODUCIBLE")


@pytest.mark.requirement("GM-TRE-041")
def test_t_tnr_021(kernel: KernelProcess) -> None:
    ok(assess(kernel, ATTEMPT2, claim="coarser-glues", refinement="U'"))
    refused(assess(kernel, ATTEMPT1, claim="coarser-glues", refinement="U'"), "F-TNR-REFINEMENT-PROMOTED")


@pytest.mark.requirement("GM-TRE-042")
def test_t_tnr_022(kernel: KernelProcess) -> None:
    refused(assess(kernel, ATTEMPT2, claim="prose-descent", witnesses=0), "F-TNR-PROSE-AS-DESCENT")
    ok(assess(kernel, ATTEMPT2, claim="prose-descent", witnesses=4))


@pytest.mark.requirement("GM-TRE-043")
def test_t_tnr_023(kernel: KernelProcess) -> None:
    refused(kernel.judge("tnr_lossless", loss_declared_none=False, witness=""), "F-TNR-LOSSLESS-BY-SILENCE")
    refused(kernel.judge("tnr_inverse", declared=False), "F-TNR-LOSSLESS-BY-SILENCE")
    ok(kernel.judge("tnr_lossless", loss_declared_none=True, witness="w:lossless"))


@pytest.mark.requirement("GM-TRE-044")
def test_t_tnr_024(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("tnr_recovery", recovered=["dimension", "weight"], required="object"), "F-TNR-INVARIANT-AS-OBJECT"
    )
    ok(kernel.judge("tnr_recovery", recovered=["dimension", "weight"], required="weight"))


LOC = {
    "kind": "site-family",
    "restriction": "res",
    "overlap": "intersection",
    "gluing": "sheaf",
    "context": [0, 1],
    "parts": [[0], [1]],
    "site_contexts": [[], [0], [1], [0, 1]],
}


@pytest.mark.requirement("GM-TRE-052")
def test_t_tnr_025(kernel: KernelProcess) -> None:
    ok(kernel.judge("tnr_localization", localization=LOC))
    refused(
        kernel.judge("tnr_localization", localization={k: v for k, v in LOC.items() if k != "kind"}),
        "F-TNR-UNTYPED-SPLIT",
    )
    refused(kernel.judge("tnr_localization", localization={**LOC, "parts": [[0]]}), "F-TNR-UNTYPED-SPLIT")
    refused(kernel.judge("tnr_fragment", semantic_boundary="b", material_boundary="b"), "F-TNR-UNTYPED-SPLIT")
    ok(
        kernel.judge(
            "tnr_fragment", semantic_boundary="degree<=4 meaningful", material_boundary="degree<=2 represented"
        )
    )


@pytest.mark.requirement("GM-TRE-053")
def test_t_tnr_026(kernel: KernelProcess) -> None:
    refused(kernel.judge("tnr_local", claim="complete-for-world", basis="exact-finite"), "F-TNR-LOCAL-OVERREACH")
    refused(kernel.judge("tnr_local", claim="exact", basis="finite"), "F-TNR-LOCAL-OVERREACH")
    ok(kernel.judge("tnr_local", claim="local", basis="exact-finite"))


@pytest.mark.requirement("GM-TRE-054")
def test_t_tnr_027(kernel: KernelProcess) -> None:
    b = {"run_boundary": "boundary:1", "report_boundary": "boundary:1"}
    refused(kernel.judge("tnr_report", kind="computed", **b, **{"as": "proved"}), "F-TNR-EVIDENCE-COLLAPSED")
    refused(kernel.judge("tnr_report", kind="timeout", **b, **{"as": "refuted"}), "F-TNR-EVIDENCE-COLLAPSED")
    refused(
        kernel.judge("tnr_report", kind="exhausted-counterexample-search", **b, **{"as": "proved"}),
        "F-TNR-EVIDENCE-COLLAPSED",
    )
    ok(kernel.judge("tnr_report", kind="checked-proof", **b, **{"as": "proved"}))
    refused(
        kernel.judge(
            "tnr_report",
            kind="checked-proof",
            run_boundary="boundary:1",
            report_boundary="boundary:2",
            **{"as": "proved"},
        ),
        "F-TNR-EVIDENCE-COLLAPSED",
    )


SOURCE = {"id": "result:1", "world": "W", "disposition": "COMPUTED", "provenance": ["task:A"]}


@pytest.mark.requirement("GM-TRE-055")
def test_t_tnr_028(kernel: KernelProcess) -> None:
    args = {"map_directed": True, "preservation": "profile:p1", "target_world": "W'", "new_id": "result:1'"}
    refused(
        kernel.judge("tnr_transport", source={**SOURCE, "disposition": "PARTIAL"}, **args), "F-TNR-TRANSPORT-REWRITES"
    )
    refused(kernel.judge("tnr_transport", source=SOURCE, **{**args, "new_id": "result:1"}), "F-TNR-TRANSPORT-REWRITES")
    v = ok(kernel.judge("tnr_transport", source=SOURCE, **args))
    assert v == {"id": "result:1'", "world": "W'", "provenance": ["task:A", "result:1"]}


@pytest.mark.requirement("GM-TRE-056")
def test_t_tnr_029(kernel: KernelProcess) -> None:
    refused(kernel.judge("tnr_eligibility", issuer="TNRA", act="promotion-request"), "F-TNR-SELF-ELIGIBILITY")
    refused(kernel.judge("tnr_eligibility", issuer="TNRA", act="submit-eligibility-request"), "F-TNR-SELF-ELIGIBILITY")
    ok(kernel.judge("tnr_eligibility", issuer="TNRA", act="return-eligibility-inputs"))
    ok(kernel.judge("tnr_eligibility", issuer="TRE", act="submit-eligibility-request"))
