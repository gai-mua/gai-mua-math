"""Campaign K2 (Problem 1) and the rising-sea conformance tests of Chapter 74 through the Lean kernel."""

from __future__ import annotations

from typing import Any

import pytest

from gaimua import outcome
from gaimua.campaigns import k2
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


@pytest.fixture(scope="module")
def event(kernel: KernelProcess) -> dict[str, Any]:
    return k2.run(kernel)


def test_k2_event(event: dict[str, Any]) -> None:
    ev = event["evidence"]
    assert ev["obstruction"]["no_root"] is True
    assert all(ev["extension"]["checks"].values())
    assert ev["extension"]["frobenius_t"] == [0, 6]
    assert ev["progress"] == "StrictProgress"
    assert set(ev["closure"]["required_grounds"]) == {"OBJECTIVE_DISCHARGED", "BOUNDED_FIXED_POINT"}
    assert [s["step_kind"] for s in event["steps"]] == [
        "probe",
        "world_successor_proposal",
        "structure_compilation",
        "validation",
        "coordination_check",
        "coordination_check",
    ]
    assert event["final_state"]["open"] == []
    assert event["final_state"]["spent"] == 6


@pytest.mark.requirement("GM-RMD-018")
def test_t_rse_001(kernel: KernelProcess) -> None:
    st = {"digest": "state:0", "open": [], "spent": 0, "stopped": False}
    unfrozen = k2.manifest()
    refused(
        kernel.judge("rs_advance", manifest=unfrozen, state=st, step=k2.step(st, "probe", "state:1")),
        "F-RSE-UNFROZEN-START",
    )
    incomplete = {k: v for k, v in k2.manifest().items() if k != "stop_conditions"}
    refused(kernel.judge("rs_freeze", manifest=incomplete), "F-RSE-UNFROZEN-START")


@pytest.mark.requirement("GM-RMD-019")
def test_t_rse_002(kernel: KernelProcess, event: dict[str, Any]) -> None:
    st = {"digest": "state:3", "open": ["o"], "spent": 3, "stopped": False}
    edited = k2.step({"digest": "state:2"}, "language_successor_proposal", "state:3b", carried=["o"])
    refused(kernel.judge("rs_advance", manifest=event["manifest"], state=st, step=edited), "F-RSE-PREDECESSOR-EDITED")


@pytest.mark.requirement("GM-RMD-020")
def test_t_rse_003(kernel: KernelProcess, event: dict[str, Any]) -> None:
    st = {"digest": "state:0", "open": [], "spent": 0, "stopped": False}
    s = k2.step(st, "probe", "state:1")
    for mutation in (
        {"frozen_predicates": ["is_square_root_of_3"]},
        {"operational_grants": {"budget": 1000, "unit": "kernel judgments"}},
    ):
        m = {**event["manifest"], **mutation}
        refused(kernel.judge("rs_advance", manifest=m, state=st, step=s), "F-RSE-MANIFEST-MUTATED")
    ok(kernel.judge("rs_advance", manifest=event["manifest"], state=st, step=s))


@pytest.mark.requirement("GM-RMD-021")
def test_t_rse_004(kernel: KernelProcess) -> None:
    m = {**k2.manifest(), "semantic_identity_projection": ["objective_ref", "remaining_budget"]}
    refused(kernel.judge("rs_freeze", manifest=m), "F-RSE-OPERATIONAL-IN-DIGEST")
    a = ok(kernel.judge("rs_freeze", manifest=k2.manifest()))
    b = ok(kernel.judge("rs_freeze", manifest={**k2.manifest(), "operational_grants": {"budget": 3}}))
    assert a["semantic_manifest_digest"] == b["semantic_manifest_digest"]
    assert a["manifest_record_digest"] != b["manifest_record_digest"]
    refused(
        kernel.judge("rs_import", material=[], import_map=[], predecessor_spent=6, inherited_spent=0),
        "F-RSE-BUDGET-RESET",
    )


@pytest.mark.requirement("GM-RMD-022")
def test_t_rse_005(kernel: KernelProcess, event: dict[str, Any]) -> None:
    st = {"digest": "state:2", "open": ["coercion"], "spent": 2, "stopped": False}
    moved = {
        **k2.step(st, "validation", "state:3"),
        "obligations_discharged": [{"id": "coercion", "by": "recategorisation"}],
    }
    refused(kernel.judge("rs_advance", manifest=event["manifest"], state=st, step=moved), "F-RSE-OBLIGATION-MOVED")
    dropped = k2.step(st, "validation", "state:3")
    refused(kernel.judge("rs_advance", manifest=event["manifest"], state=st, step=dropped), "F-RSE-OBLIGATION-LOST")


@pytest.mark.requirement("GM-RMD-023")
def test_t_rse_006(event: dict[str, Any]) -> None:
    assert event["evidence"]["shortcuts"] == {
        "deleted predicate": "F-RSE-PREDICATE-DELETED",
        "forgotten invariant": "F-RSE-INVARIANT-FORGOTTEN",
        "weakened equality": "F-RSE-EQUALITY-WEAKENED",
        "renamed unknown": "F-RSE-UNKNOWN-RENAMED",
    }


@pytest.mark.requirement("GM-RMD-025")
def test_t_rse_008(kernel: KernelProcess) -> None:
    comps = [
        {"name": "translation_error", "before": 2, "after": 1, "better": "lower"},
        {"name": "binder_order", "before": 1, "after": 0},
    ]
    refused(kernel.judge("rs_progress", declared=[], components=comps, aggregate=True), "F-RSE-SCORE-AGGREGATED")
    assert ok(kernel.judge("rs_progress", declared=[], components=comps)) == "Incomparability"
    refused(
        kernel.judge("rs_progress", declared=[], components=[{"name": "generation_index", "before": 1, "after": 2}]),
        "F-RSE-SCORE-AGGREGATED",
    )


@pytest.mark.requirement("GM-RMD-026")
def test_t_rse_009(kernel: KernelProcess) -> None:
    all6 = [
        "no_language_successor",
        "no_world_pressure",
        "treaties_fresh",
        "blocking_obligations_discharged",
        "semantic_digest_stable",
        "ledgers_monotone",
    ]
    refused(kernel.judge("rs_fixed_point", met=all6, rechecks=0), "F-RSE-FALSE-FIXED-POINT")
    refused(kernel.judge("rs_fixed_point", met=all6, rechecks=2, shared_assumption=True), "F-RSE-FALSE-FIXED-POINT")
    refused(kernel.judge("rs_fixed_point", met=all6, rechecks=2, exiled=["pentagon"]), "F-RSE-FIXED-POINT-BY-EXILE")
    refused(kernel.judge("rs_fixed_point", met=all6[:-1], rechecks=2), "F-RSE-FALSE-FIXED-POINT")


@pytest.mark.requirement("GM-RMD-027")
def test_t_rse_010(kernel: KernelProcess, event: dict[str, Any]) -> None:
    c = {**event["closure"], "terminal_grounds": ["BOUNDED_FIXED_POINT"]}
    refused(
        kernel.judge("rs_close", facts={"objective_discharged": True, "fixed_point_accepted": True}, closure=c),
        "F-RSE-GROUND-SUPPRESSED",
    )
    st = {**event["final_state"], "stopped": True}
    refused(
        kernel.judge("rs_advance", manifest=event["manifest"], state=st, step=k2.step(st, "probe", "state:9")),
        "F-RSE-CLOSURE-REOPENED",
    )


@pytest.mark.requirement("GM-RMD-028")
def test_t_rse_011(kernel: KernelProcess, event: dict[str, Any]) -> None:
    refused(
        kernel.judge(
            "rs_close",
            facts={"objective_discharged": True, "fixed_point_accepted": True},
            closure=event["closure"],
            activate=True,
        ),
        "F-RSE-CLOSURE-ACTIVATES",
    )


@pytest.mark.requirement("GM-RMD-029")
def test_t_rse_012(kernel: KernelProcess, event: dict[str, Any]) -> None:
    c = {**event["closure"], "difficulty_verdict": {"benchmark": "x"}}
    refused(
        kernel.judge("rs_close", facts={"objective_discharged": True, "fixed_point_accepted": True}, closure=c),
        "F-RSE-GAIN-UNBENCHMARKED",
    )
    ok(
        kernel.judge(
            "rs_close", facts={}, closure={**c, "terminal_grounds": [], "difficulty_verdict": "NoMeasurableGain"}
        )
    )


@pytest.mark.requirement("GM-RMD-030")
def test_t_rse_013(kernel: KernelProcess) -> None:
    refused(
        kernel.judge(
            "rs_import",
            material=["pentagon", "partial-treaty"],
            import_map=[{"item": "pentagon", "disposition": "applicable"}],
            predecessor_spent=6,
            inherited_spent=6,
        ),
        "F-RSE-SILENT-INHERITANCE",
    )
    ok(
        kernel.judge(
            "rs_import",
            material=["pentagon", "partial-treaty"],
            import_map=[
                {"item": "pentagon", "disposition": "applicable"},
                {"item": "partial-treaty", "disposition": "provenance"},
            ],
            predecessor_spent=6,
            inherited_spent=6,
        )
    )


@pytest.mark.requirement("GM-RMD-031")
def test_t_rse_015(kernel: KernelProcess, event: dict[str, Any]) -> None:
    st = {"digest": "state:0", "open": [], "spent": 0, "stopped": False}
    collapsed = {**k2.step(st, "validation", "state:1"), "authority_effect": "VALIDATE_AND_PROMOTE"}
    refused(
        kernel.judge("rs_advance", manifest=event["manifest"], state=st, step=collapsed), "F-RSE-AUTHORITY-COLLAPSED"
    )


@pytest.mark.requirement("GM-MTH-029", "GM-ALG-049")
def test_t_etl_003_and_t_etc_002(kernel: KernelProcess) -> None:
    # F7[t]/(t^2 - 3): basis {1, t}, t*t = 3; trace pairing [[2, 0], [0, 6]], nonsingular mod 7
    field = {"p": 7, "dimension": 2, "unit": [1, 0], "structure_constants": [[[1, 0], [0, 1]], [[0, 1], [3, 0]]]}
    v = ok(kernel.judge("etale", algebra=field))
    assert v["trace_pairing"] == [[2, 0], [0, 6]]
    # F7[t]/(t^2): t*t = 0, the trace pairing [[2, 0], [0, 0]] is singular: finite and flat, not étale
    dual = {**field, "structure_constants": [[[1, 0], [0, 1]], [[0, 1], [0, 0]]]}
    o = refused(kernel.judge("etale", algebra=dual), "F-ETL-FLAT-AS-ETALE")
    assert "unramified" in o.detail
    refused(kernel.judge("etale", algebra=field, finite_dimension_only=True), "F-ETC-FINITE-AS-ETALE")


Z2_ON_2 = {"points": 2, "permutations": [[0, 1], [1, 0]], "table": [[0, 1], [1, 0]], "identity": 0}


@pytest.mark.requirement("GM-ALG-051")
def test_t_etc_004(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("action", action=Z2_ON_2))
    assert v["order"] == 2
    assert v["galois_category_certified"] is False
    assert v["orbits"] == [[0, 1]]
    refused(kernel.judge("action", action=Z2_ON_2, claim="GaloisCategory"), "F-ETC-FRAGMENT-AS-CATEGORY")
    bad = {**Z2_ON_2, "table": [[0, 1], [1, 1]]}
    refused(kernel.judge("action", action=bad), "F-ETC-FRAGMENT-AS-CATEGORY")


@pytest.mark.requirement("GM-ALG-052")
def test_t_etc_005(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("action_quotient", action=Z2_ON_2))
    assert v["order"] == 2
    assert v["pi1_origin"] == "unestablished"
    refused(kernel.judge("action_quotient", action=Z2_ON_2, name="EtaleFundamentalGroup"), "F-ETC-FINITE-AS-PROFINITE")
