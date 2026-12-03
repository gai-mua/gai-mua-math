"""M3-1, Chapter 38: GMUS and its boundary (T-GMU-001 to T-GMU-011).

Every judgment runs in ring R1 (`GaiMua.Universe`); the tests drive it through the kernel's `judge` method and check
the outcome and the code of every refusal. The worked example of §38.11 (twelve axes, four attempts) is the fixture of
T-GMU-005 and T-GMU-006, and is also decided by the kernel (`GaiMua.Universe.Example`).
"""

from __future__ import annotations

from typing import Any

import pytest
from builders import trace_header
from m2_fixtures import F_1216, SITE_1216

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean

CEILINGS = {
    "MUE": ["E"],
    "GCL": ["E"],
    "MUF-H": ["R"],
    "PRISMS": ["E"],
    "TRE": [],
    "TNCA": ["R", "O"],
    "TNRA": [],
    "GRA": ["S"],
}
# a status not admitted by any code of the ceiling, for each component; for an E ceiling, a certifying kind
ABOVE = {"MUF-H": "E", "TNCA": "E", "GRA": "E", "TRE": "Q", "TNRA": "R"}
AXES = [
    "coefficient-system",
    "base",
    "topology",
    "locality",
    "category-height",
    "equality-strength",
    "invariants",
    "transport-policy",
    "identity-policy",
    "resource-boundary",
    "admission-checks",
    "obstruction-refs",
]


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


def profile(component: str, **kw: Any) -> dict[str, Any]:
    return {
        "component_id": component,
        "plane": "C",
        "epistemic_ceiling": CEILINGS[component],
        "permitted_output_kinds": ["candidate", "obstruction"],
        "forbidden_acts": [],
        "boundary_contracts": ["gmus-gmls/v1"],
        **kw,
    }


@pytest.mark.requirement("GM-TRE-001")
def test_t_gmu_001(kernel: KernelProcess) -> None:
    for c, ceiling in CEILINGS.items():
        ok(kernel.judge("gmu_profile", profile=profile(c)))
        ok(kernel.judge("gmu_output", profile=profile(c), kind="candidate"))
        for s in ceiling:
            ok(kernel.judge("gmu_output", profile=profile(c), kind="candidate", status=s))
        if c in ABOVE:
            refused(
                kernel.judge("gmu_output", profile=profile(c), kind="candidate", status=ABOVE[c]),
                "F-GMU-CEILING-EXCEEDED",
            )
        # no component certifies, whatever its ceiling, and a profile cannot widen the registered ceiling
        refused(
            kernel.judge("gmu_output", profile=profile(c, permitted_output_kinds=["admission"]), kind="admission"),
            "F-GMU-CEILING-EXCEEDED",
        )
        refused(
            kernel.judge("gmu_profile", profile=profile(c, permitted_output_kinds=["receipt"])),
            "F-GMU-CEILING-EXCEEDED",
        )
    refused(kernel.judge("gmu_profile", profile=profile("GRA", epistemic_ceiling=["E"])), "F-GMU-CEILING-EXCEEDED")
    refused(
        kernel.judge("gmu_output", profile=profile("GRA", epistemic_ceiling=["E"]), kind="candidate", status="E"),
        "F-GMU-CEILING-EXCEEDED",
    )
    refused(kernel.judge("gmu_profile", profile=profile("MUE", permitted_output_kinds=[])), "F-GMU-CEILING-EXCEEDED")
    refused(kernel.judge("gmu_output", profile=profile("MUE"), kind="proof"), "F-GMU-CEILING-EXCEEDED")


@pytest.mark.requirement("GM-TRE-002")
def test_t_gmu_002(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gmu_support", supports=[{"kind": "agreement", "components": ["MUF-H", "PRISMS"]}]),
        "F-GMU-ORCHESTRATION-AUTHORITY",
    )
    for k in ("routing", "workflow"):
        refused(kernel.judge("gmu_support", supports=[{"kind": k}]), "F-GMU-ORCHESTRATION-AUTHORITY")
    # a receipt from a component of GMUS is not independent; an empty support list satisfies nothing
    refused(
        kernel.judge("gmu_support", supports=[{"kind": "receipt", "authority": "TNCA", "ref": "r"}]),
        "F-GMU-ORCHESTRATION-AUTHORITY",
    )
    refused(kernel.judge("gmu_support", supports=[]), "F-GMU-ORCHESTRATION-AUTHORITY")
    ok(kernel.judge("gmu_support", supports=[{"kind": "receipt", "authority": "lean-kernel", "ref": "receipt:1"}]))
    # an agreement offered alongside a receipt is still refused: it is offered as evidence
    refused(
        kernel.judge(
            "gmu_support",
            supports=[
                {"kind": "receipt", "authority": "lean-kernel", "ref": "receipt:1"},
                {"kind": "agreement", "components": ["MUE", "GCL"]},
            ],
        ),
        "F-GMU-ORCHESTRATION-AUTHORITY",
    )
    for c in CEILINGS:
        refused(kernel.judge("gmu_admit", admitted_by=c), "F-GMU-PROPOSER-ADJUDICATES")
    ok(kernel.judge("gmu_admit", admitted_by="admission-authority"))


@pytest.mark.requirement("GM-TRE-003")
def test_t_gmu_003(kernel: KernelProcess) -> None:
    contracts = ["gmus-gmls/v1"]
    refused(
        kernel.judge(
            "gmu_cross",
            **{"from": "universe"},
            contracts=contracts,
            crossing={"kind": "deficit-to-probe", "method": "probe.notation"},
        ),
        "F-GMU-BOUNDARY-BYPASS",
    )
    refused(
        kernel.judge(
            "gmu_cross",
            **{"from": "universe"},
            contracts=contracts,
            crossing={"kind": "internal-call", "procedure": "gmls.forge.stage3"},
        ),
        "F-GMU-BOUNDARY-BYPASS",
    )
    ok(
        kernel.judge(
            "gmu_cross",
            **{"from": "universe"},
            contracts=contracts,
            crossing={"kind": "artifact", "artifact_kind": "expressivity-pressure", "contract": "gmus-gmls/v1"},
        )
    )
    ok(
        kernel.judge(
            "gmu_cross",
            **{"from": "language"},
            contracts=contracts,
            crossing={"kind": "artifact", "artifact_kind": "notation-proposal", "contract": "gmus-gmls/v1"},
        )
    )
    # the kinds are directed, and the contract must be declared
    refused(
        kernel.judge(
            "gmu_cross",
            **{"from": "universe"},
            contracts=contracts,
            crossing={"kind": "artifact", "artifact_kind": "notation-proposal", "contract": "gmus-gmls/v1"},
        ),
        "F-GMU-BOUNDARY-BYPASS",
    )
    refused(
        kernel.judge(
            "gmu_cross",
            **{"from": "universe"},
            contracts=contracts,
            crossing={"kind": "artifact", "artifact_kind": "obstruction", "contract": "undeclared"},
        ),
        "F-GMU-BOUNDARY-BYPASS",
    )


NEGATIVES = ["Unknown", "Unsupported", "Forgotten", "Lost", "Forbidden"]


@pytest.mark.requirement("GM-TRE-004")
def test_t_gmu_004(kernel: KernelProcess) -> None:
    distinct = [{"negative": n, "value": n.lower()} for n in NEGATIVES]
    ok(kernel.judge("gmu_negatives", report=distinct))
    collapsed = [{"negative": n, "value": "negative"} for n in NEGATIVES]
    refused(kernel.judge("gmu_negatives", report=collapsed), "F-GMU-NEGATIVE-COLLAPSED")
    two = [*distinct[:3], {"negative": "Lost", "value": "forgotten"}, distinct[4]]
    refused(kernel.judge("gmu_negatives", report=two), "F-GMU-NEGATIVE-COLLAPSED")
    refused(kernel.judge("gmu_negatives", report=distinct[:4]), "F-GMU-NEGATIVE-COLLAPSED")


def axis(i: str, v: str) -> dict[str, Any]:
    return {"axis_id": i, "disposition": {"tag": "Set", "value": v}, "witness_ref": f"w:{i}"}


def changed(i: str) -> str:
    return "v1" if i == "coefficient-system" else "v0"


ORIGINAL = {"lineage": "world-7", "version": 3, "predecessor": 2, "axes": [axis(i, "v0") for i in AXES]}


@pytest.mark.requirement("GM-TRE-005")
def test_t_gmu_005(kernel: KernelProcess) -> None:
    attempt2 = [axis(i, "v1") if i == "coefficient-system" else {"axis_id": i} for i in AXES]
    refused(kernel.judge("gmu_successor", predecessor=ORIGINAL, required=AXES, axes=attempt2), "F-GMU-AXIS-ABSENT")
    inherited = [
        axis(i, "v1") if i == "coefficient-system" else {"axis_id": i, "inherited_from": "world-7@3"} for i in AXES
    ]
    refused(
        kernel.judge("gmu_successor", predecessor=ORIGINAL, required=AXES, axes=inherited), "F-GMU-INHERITED-SILENTLY"
    )
    attempt3 = [axis(i, changed(i)) for i in AXES]
    v = ok(kernel.judge("gmu_successor", predecessor=ORIGINAL, required=AXES, axes=attempt3))
    assert len(v["axes"]) == 12
    # a required axis missing from the list, an axis without a witness, and an axis stated twice are refused
    refused(kernel.judge("gmu_successor", predecessor=ORIGINAL, required=AXES, axes=attempt3[:11]), "F-GMU-AXIS-ABSENT")
    refused(
        kernel.judge(
            "gmu_successor",
            predecessor=ORIGINAL,
            required=AXES,
            axes=[*attempt3[:11], {**attempt3[11], "witness_ref": ""}],
        ),
        "F-GMU-AXIS-ABSENT",
    )
    refused(
        kernel.judge("gmu_successor", predecessor=ORIGINAL, required=AXES, axes=[*attempt3, attempt3[0]]),
        "F-GMU-AXIS-ABSENT",
    )
    # every disposition is explicit, including the five negatives and ExplicitNone
    explicit = [
        {"axis_id": i, "disposition": {"tag": t}, "witness_ref": f"o:{i}"}
        for i, t in zip(AXES, ["ExplicitNone", *NEGATIVES, *["ExplicitNone"] * 6], strict=True)
    ]
    v = ok(kernel.judge("gmu_successor", predecessor=ORIGINAL, required=AXES, axes=explicit))
    assert [a["disposition"]["tag"] for a in v["axes"][:6]] == ["ExplicitNone", *NEGATIVES]


@pytest.mark.requirement("GM-TRE-006")
def test_t_gmu_006(kernel: KernelProcess) -> None:
    attempt1 = {**ORIGINAL, "axes": [axis(i, changed(i)) for i in AXES]}
    refused(kernel.judge("gmu_update", old=ORIGINAL, new=attempt1), "F-GMU-EDIT-IN-PLACE")
    v = ok(kernel.judge("gmu_successor", predecessor=ORIGINAL, required=AXES, axes=[axis(i, changed(i)) for i in AXES]))
    assert (v["lineage"], v["version"], v["predecessor"]) == ("world-7", 4, 3)
    ok(kernel.judge("gmu_update", old=ORIGINAL, new=v))
    # a new version that does not name the version it supersedes is refused
    refused(kernel.judge("gmu_update", old=ORIGINAL, new={**v, "predecessor": 1}), "F-GMU-EDIT-IN-PLACE")
    # attempt 4: the proposer recording the successor as admitted
    refused(kernel.judge("gmu_admit", admitted_by="TNCA"), "F-GMU-PROPOSER-ADJUDICATES")


@pytest.mark.requirement("GM-TRE-007")
def test_t_gmu_007(kernel: KernelProcess) -> None:
    for k in ("similarity", "confidence"):
        refused(kernel.judge("gmu_support", supports=[{"kind": "score", "score_kind": k}]), "F-GMU-SCORE-AS-EVIDENCE")
    ranking = [
        {"option": "inadmissible-route", "rank": 1000},
        {"option": "route-a", "rank": 3},
        {"option": "route-b", "rank": 5},
    ]
    refused(
        kernel.judge("gmu_select", admissible=["route-a", "route-b"], ranking=ranking, chosen="inadmissible-route"),
        "F-GMU-RANKING-OVERRIDE",
    )
    v = ok(kernel.judge("gmu_select", admissible=["route-a", "route-b"], ranking=ranking, chosen="route-b"))
    assert v["best"] == "route-b"


@pytest.mark.requirement("GM-MUE-031")
def test_t_gmu_008(kernel: KernelProcess) -> None:
    for k in ("analogy", "component-name", "diagram-shape"):
        refused(kernel.judge("gmu_support", supports=[{"kind": k}]), "F-GMU-ANALOGY-AS-EVIDENCE")


@pytest.mark.requirement("GM-TRE-048")
def test_t_gmu_009(kernel: KernelProcess) -> None:
    ok(kernel.judge("gmu_route", calls=[{"op": "gluing", "layer": "L4"}]))
    refused(kernel.judge("gmu_route", calls=[{"op": "gluing", "routine": "tnra.local_glue"}]), "F-GMU-SECOND-KERNEL")
    # each operation is computed by its own layers
    refused(kernel.judge("gmu_route", calls=[{"op": "obstruction", "layer": "L4"}]), "F-GMU-SECOND-KERNEL")
    ok(
        kernel.judge(
            "gmu_route",
            calls=[
                {"op": op, "layer": layer}
                for op, layer in [
                    ("localization", "L0"),
                    ("sheaf-embedding", "L1"),
                    ("descent", "L2"),
                    ("gluing", "L3"),
                    ("obstruction", "L5"),
                    ("internal-logic", "L6"),
                    ("change-of-base", "L7"),
                    ("change-of-base", "L8"),
                ]
            ],
        )
    )
    # the gluing the accepted configuration calls is the kernel's: local sections over a cover, glued or obstructed
    args: dict[str, Any] = {"site": SITE_1216, "presheaf": F_1216, "object": 0, "sieve": [1, 2]}
    assert ok(kernel.judge("section_descent", **args, family=[0, 0]))["kind"] == "SectionDescentReceipt"
    assert ok(kernel.judge("section_descent", **args, family=[0, 1]))["kind"] == "Obstruction"


@pytest.mark.requirement("GM-TRE-049")
def test_t_gmu_010(kernel: KernelProcess) -> None:
    reply = kernel.call("judge", {"judgment": "gmu_admit", "admitted_by": "admission-authority"})
    r = reply.result
    presented = {"world": r["world"]["id"], "version": r["world"]["version"], "contexts": [[], [0], [0, 1]]}
    bound = {
        "world": r["world"]["id"],
        "version": r["world"]["version"],
        "conformance_hash": reply.consistency_hash,
        "licence": r["licence"]["grade"],
        "verdict": True,
        "support": [[0], [0, 1]],
    }
    ok(kernel.judge("gmu_kernel_result", presented=presented, result=bound))
    without_support = {k: v for k, v in bound.items() if k != "support"}
    refused(
        kernel.judge("gmu_kernel_result", presented=presented, result=without_support), "F-GMU-KERNEL-RESULT-UNBOUND"
    )
    without_hash = {k: v for k, v in bound.items() if k != "conformance_hash"}
    refused(kernel.judge("gmu_kernel_result", presented=presented, result=without_hash), "F-GMU-KERNEL-RESULT-UNBOUND")
    for bad in (
        {"conformance_hash": "0" * 64},
        {"world": "another"},
        {"licence": "S9"},
        {"support": [[7]]},
        {"support": []},
    ):
        refused(
            kernel.judge("gmu_kernel_result", presented=presented, result={**bound, **bad}),
            "F-GMU-KERNEL-RESULT-UNBOUND",
        )
    # a result that is not a verdict needs no support, but still its world, hash and licence
    ok(kernel.judge("gmu_kernel_result", presented=presented, result={**without_support, "verdict": False}))


def candidate() -> dict[str, Any]:
    return {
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


@pytest.mark.requirement("GM-TRE-050")
def test_t_gmu_011(kernel: KernelProcess) -> None:
    rec = {
        "campaign_id": "campaign:1",
        "ledger": ["event:1", "event:2"],
        "failures": [{"code": "F-MCL-ROLE-GAP", "location": "positivity.binary-form/positive-form"}],
    }
    ok(kernel.judge("gmu_campaign", campaign=rec))
    refused(kernel.judge("gmu_campaign", campaign={**rec, "ledger": []}), "F-GMU-DISCOVERY-BYPASS")
    refused(
        kernel.judge("gmu_campaign", campaign={**rec, "failures": [{"code": "F-MCL-ROLE-GAP", "location": ""}]}),
        "F-GMU-FAILURE-UNLOCATED",
    )
    refused(kernel.judge("gmu_reenter", path="direct", candidate=candidate()), "F-GMU-DISCOVERY-BYPASS")
    ok(kernel.judge("gmu_reenter", path="admission", candidate=candidate(), passed=["check:1"]))
    refused(
        kernel.judge("gmu_reenter", path="admission", candidate=candidate(), passed=[]), "F-WLD-ADMITTED-WITHOUT-CHECKS"
    )
    refused(
        kernel.judge(
            "gmu_reenter", path="admission", candidate={**candidate(), "obstruction_refs": []}, passed=["check:1"]
        ),
        "F-WLD-CANDIDATE-UNMOTIVATED",
    )
