"""M3-1, Chapter 40: GCL, the semantic floor (T-GCL-001 to T-GCL-006).

The worked example of §40.7 is run with its base read as 𝔽₂: presentation A is 𝔽₂[x]/(x² + x + 1) by generator and
relation, presentation B is 𝔽₄ by its multiplication table on the basis (1, ω), ω² = 1 + ω. (The frozen text writes
𝔽₄[x]/(x² + x + 1), which is not a field since x² + x + 1 splits over 𝔽₄; the reading used here is the one under which
the example's claims hold, and the discrepancy is recorded for S3.5.) The comparison x ↦ ω is verified at the floor
by ring R1 (`GaiMua.Universe.Floor.verifyComparison`) and decided by the kernel (`Floor.Example`).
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


def pres(kind: str = "finitely-presented-algebra", **kw: Any) -> dict[str, Any]:
    return {
        "kind": kind,
        "base": "F_2",
        "size": 3,
        "normal_form": "remainder-mod-f",
        "verified_on_construction": ["monic", "coefficients-reduced"],
        **kw,
    }


A = {"p": 2, "f": [1, 1, 1]}
B = {"p": 2, "n": 2, "one": [1, 0], "table": [[[1, 0], [0, 1]], [[0, 1], [1, 1]]]}


@pytest.mark.requirement("GM-MUE-017")
def test_t_gcl_001(kernel: KernelProcess) -> None:
    refused(kernel.judge("gcl_value"), "F-GCL-UNREDUCED")
    ok(kernel.judge("gcl_value", reduction=pres()))
    refused(kernel.judge("gcl_value", reduction=pres(kind="oracle")), "F-GCL-KIND-UNREGISTERED")


@pytest.mark.requirement("GM-MUE-018")
def test_t_gcl_002(kernel: KernelProcess) -> None:
    refused(kernel.judge("gcl_claim", named="the field with four elements"), "F-GCL-CLAIM-UNPRESENTED")
    ok(kernel.judge("gcl_claim", presented=pres()))


@pytest.mark.requirement("GM-MUE-019")
def test_t_gcl_003(kernel: KernelProcess) -> None:
    group_by_relations = pres(kind="group-by-generators-and-relations")
    refused(kernel.judge("gcl_presentation", presentation=group_by_relations), "F-GCL-KIND-UNREGISTERED")
    r = refused(
        kernel.judge("gcl_ask", presentation=group_by_relations, question="order", envelope=100),
        "F-GCL-KIND-UNREGISTERED",
    )
    assert r.field == "kind"
    added = [{"kind": "group-by-generators-and-relations", "questions": ["order"]}]
    # extending the founding epoch in place is refused; a successor epoch admits the kind there and only there
    refused(
        kernel.judge("gcl_extend", epoch="GAI-MUA-2026-08-07", successor="GAI-MUA-2026-08-07", added=added),
        "F-GCL-KIND-EXTENDED",
    )
    v = ok(kernel.judge("gcl_extend", epoch="GAI-MUA-2026-08-07", successor="epoch:2", added=added))
    assert v["epochs"][0] == "epoch:2"
    successors = [{"epoch": "GAI-MUA-2026-08-07", "successor": "epoch:2", "added": added}]
    ok(
        kernel.judge(
            "gcl_presentation", presentation={**group_by_relations, "epoch_id": "epoch:2"}, successors=successors
        )
    )
    refused(
        kernel.judge("gcl_presentation", presentation=group_by_relations, successors=successors),
        "F-GCL-KIND-UNREGISTERED",
    )
    refused(kernel.judge("gcl_presentation", presentation=pres(base="F_4")), "F-GCL-KIND-UNREGISTERED")


@pytest.mark.requirement("GM-MUE-020")
def test_t_gcl_004(kernel: KernelProcess) -> None:
    # before: a question about A is not answered on B
    refused(
        kernel.judge("gcl_answer", asked="presentation:A", computed_on="presentation:B", verified=[]),
        "F-GCL-COMPARISON-ASSUMED",
    )
    # the comparison x -> omega is supplied and verified at the floor
    v = ok(kernel.judge("gcl_compare", left=A, right=B, image=[0, 1]))
    assert v["strength"] == "Isomorphism"
    # after: the question transports along the verified comparison
    ok(
        kernel.judge(
            "gcl_answer",
            asked="presentation:A",
            computed_on="presentation:B",
            verified=[["presentation:A", "presentation:B"]],
        )
    )
    # maps that are not isomorphisms are refused: x -> 1 and x -> 0 are not roots of x^2 + x + 1
    for image in ([1, 0], [0, 0]):
        refused(kernel.judge("gcl_compare", left=A, right=B, image=image), "F-GCL-COMPARISON-ASSUMED")
    # another algebra (omega^2 = omega, that is F_2 x F_2), in which omega is no root of x^2 + x + 1; a table whose
    # entries are not reduced mod p (not a floor datum, though it computes the same products); a non-prime base;
    # and a dimension mismatch: all are refused
    refused(
        kernel.judge("gcl_compare", left=A, right={**B, "table": [[[1, 0], [0, 1]], [[0, 1], [0, 1]]]}, image=[0, 1]),
        "F-GCL-COMPARISON-ASSUMED",
    )
    refused(
        kernel.judge("gcl_compare", left=A, right={**B, "table": [[[3, 0], [0, 3]], [[0, 3], [3, 3]]]}, image=[0, 1]),
        "F-GCL-COMPARISON-ASSUMED",
    )
    refused(
        kernel.judge("gcl_compare", left={"p": 4, "f": [1, 1, 1]}, right={**B, "p": 4}, image=[0, 1]),
        "F-GCL-COMPARISON-ASSUMED",
    )
    refused(
        kernel.judge("gcl_compare", left={"p": 2, "f": [1, 1, 0, 1]}, right=B, image=[0, 1]), "F-GCL-COMPARISON-ASSUMED"
    )
    # a root that does not generate: 0 is a root of x^2, and 1, 0 span a line of F_4
    refused(
        kernel.judge("gcl_compare", left={"p": 2, "f": [0, 0, 1]}, right=B, image=[0, 0]), "F-GCL-COMPARISON-ASSUMED"
    )
    # the first question of §40.7, decided on presentation A by its normal form
    assert ok(kernel.judge("gcl_member", algebra=A, element=[1, 1, 1]))["zero"] is True
    assert ok(kernel.judge("gcl_member", algebra=A, element=[0, 1]))["zero"] is False


@pytest.mark.requirement("GM-MUE-021")
def test_t_gcl_005(kernel: KernelProcess) -> None:
    codes = set()
    r = refused(
        kernel.judge("gcl_ask", presentation=pres(kind="oracle"), question="membership", envelope=10),
        "F-GCL-KIND-UNREGISTERED",
    )
    codes.add(r.code)
    r = refused(kernel.judge("gcl_ask", presentation=pres(), question="isomorphism", envelope=10), "F-GCL-EFFECTIVITY")
    assert "isomorphism" in r.detail
    codes.add(r.code)
    r = refused(kernel.judge("gcl_ask", presentation=pres(size=50), question="membership", envelope=10), "F-GCL-BOUND")
    assert "10" in r.detail
    codes.add(r.code)
    assert len(codes) == 3
    ok(kernel.judge("gcl_ask", presentation=pres(), question="membership", envelope=10))
    refused(
        kernel.judge("gcl_report", returned="F-GCL-BOUND", reported="F-GCL-EFFECTIVITY"), "F-GCL-REFUSAL-MISREPORTED"
    )
    ok(kernel.judge("gcl_report", returned="F-GCL-BOUND", reported="F-GCL-BOUND"))


@pytest.mark.requirement("GM-MUE-038")
def test_t_gcl_006(kernel: KernelProcess) -> None:
    carrier = {
        "kind": "representation-carrier",
        "coefficients": "Q_l",
        "size": {"finite_dimensional": 4, "scope": "scope:sealed-1"},
    }
    ok(kernel.judge("gcl_carrier", carrier=carrier))
    refused(kernel.judge("gcl_carrier", carrier={**carrier, "size": {}}), "F-GCL-CARRIER-UNTYPED")
    refused(kernel.judge("gcl_carrier", carrier={**carrier, "coefficients": ""}), "F-GCL-CARRIER-UNTYPED")
    refused(
        kernel.judge("gcl_carrier", carrier={**carrier, "size": {"finite_dimensional": 4, "scope": ""}}),
        "F-GCL-CARRIER-UNTYPED",
    )
    refused(kernel.judge("gcl_finite_set", carrier=carrier), "F-GCL-CARRIER-UNTYPED")
    finite = {**carrier, "size": {"finite_set": 16, "scope": "scope:sealed-1"}}
    assert ok(kernel.judge("gcl_finite_set", carrier=finite))["cardinality"] == 16
    left, right = [[1, 0], [0, 1]], [[1, 0], [1, 1]]
    refused(kernel.judge("gcl_difference", left=left, right=right), "F-GCL-CARRIER-UNTYPED")
    refused(kernel.judge("gcl_difference", left=left, right=right, recorded=[[0, 0], [0, 0]]), "F-GCL-CARRIER-UNTYPED")
    ok(kernel.judge("gcl_difference", left=left, right=right, recorded=[[0, 0], [-1, 0]]))
    ok(kernel.judge("gcl_difference", left=left, right=left))
