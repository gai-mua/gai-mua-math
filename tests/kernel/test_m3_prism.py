"""M3-1, Chapter 42: realisation prisms and non-equivalence (T-PRS-001 to T-PRS-007).

The fixture of §42.8 is three realisations of one diagram: point counting, the zeta numerator and supplied l-adic
data. The coefficient values are the fixture's, chosen to exhibit one agreement over a range and one disagreement in
one coefficient; they are not data of any curve. The comparison is computed exactly by ring R1
(`GaiMua.Universe.Prism.compare`).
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


REALISATIONS = ["point-count", "zeta-numerator", "l-adic-supplied"]
POINT_COUNT = [1, 2, 4, 8, 16]
ZETA = [1, 2, 4, 8, 17]
SUPPLIED = [1, 2, 5, 8, 16]


def rec(left: str, right: str, **kw: Any) -> dict[str, Any]:
    return {
        "left": left,
        "right": right,
        "performed": True,
        "reason": "",
        "invariants": ["frobenius-charpoly"],
        "range": "full",
        "outcome": "NonEquivalence",
        "strength": "NonIdentifying",
        "witness": "coefficient 2: 4 vs 5",
        **kw,
    }


RECORDS = [
    rec(
        "point-count",
        "zeta-numerator",
        outcome="Agreement",
        strength="Comparable",
        range="k<=4",
        witness=None,
        invariants=["zeta-numerator-coefficients"],
    ),
    rec("point-count", "l-adic-supplied"),
    rec("zeta-numerator", "l-adic-supplied"),
]


@pytest.mark.requirement("GM-MUE-026")
def test_t_prs_001(kernel: KernelProcess) -> None:
    ok(kernel.judge("prs_prism", realisations=REALISATIONS, records=RECORDS))
    refused(kernel.judge("prs_prism", realisations=REALISATIONS, records=RECORDS[:2]), "F-PRS-PAIR-UNRECORDED")
    not_run = rec(
        "zeta-numerator", "l-adic-supplied", performed=False, reason="no coefficient treaty", outcome="Indeterminate"
    )
    ok(kernel.judge("prs_prism", realisations=REALISATIONS, records=[*RECORDS[:2], not_run]))
    refused(
        kernel.judge("prs_prism", realisations=REALISATIONS, records=[*RECORDS[:2], {**not_run, "reason": ""}]),
        "F-PRS-PAIR-UNRECORDED",
    )
    refused(
        kernel.judge("prs_prism", realisations=REALISATIONS, records=[*RECORDS, RECORDS[0]]), "F-PRS-PAIR-UNRECORDED"
    )


@pytest.mark.requirement("GM-MUE-027")
def test_t_prs_002(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("prs_compare", range=4, left=POINT_COUNT, right=ZETA))
    assert v == {"outcome": "Agreement", "range": 4, "strength": "Comparable"}
    refused(
        kernel.judge("prs_prism", realisations=REALISATIONS, records=[{**RECORDS[0], "range": None}, *RECORDS[1:]]),
        "F-PRS-RANGE-ABSENT",
    )
    refused(
        kernel.judge(
            "prs_prism", realisations=REALISATIONS, records=[{**RECORDS[0], "strength": "Isomorphism"}, *RECORDS[1:]]
        ),
        "F-PRS-AGREEMENT-AS-IDENTITY",
    )
    refused(kernel.judge("prs_substitute", record=RECORDS[0]), "F-PRS-SUBSTITUTION")


@pytest.mark.requirement("GM-MUE-028")
def test_t_prs_003(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("prs_compare", range=5, left=POINT_COUNT, right=SUPPLIED))
    assert v == {"outcome": "NonEquivalence", "index": 2, "left": [4, 1], "right": [5, 1]}  # rationals as [num, den]
    ok(kernel.judge("prs_resolve", how="record"))
    refused(kernel.judge("prs_resolve", how="average"), "F-PRS-DISAGREEMENT-AVERAGED")
    refused(kernel.judge("prs_resolve", how="select"), "F-PRS-DISAGREEMENT-SELECTED")
    ok(kernel.judge("prs_resolve", how="select", independent_argument="receipt:erratum-check"))
    refused(
        kernel.judge(
            "prs_prism", realisations=REALISATIONS, records=[RECORDS[0], {**RECORDS[1], "witness": None}, RECORDS[2]]
        ),
        "F-PRS-WITNESS-ABSENT",
    )


NONEQ = {
    "relation": "isomorphism of l-adic realisations",
    "level": "Isomorphism",
    "world": "curves/F4",
    "object_class": "smooth projective curves",
    "scope": "the proxy of §39.10",
    "observable": "frobenius-charpoly",
    "preservation": "an isomorphism of realisations preserves the characteristic polynomial",
    "failing_observations": ["coefficient 2: 4 vs 5"],
    "step_evidence": ["receipt:charpoly-A", "receipt:charpoly-B"],
    "does_not_establish": ["either-realisation-incorrect", "a claim about the motive"],
    "location": "coefficient 2",
}


@pytest.mark.requirement("GM-MUE-029")
def test_t_prs_004(kernel: KernelProcess) -> None:
    ok(kernel.judge("prs_statement", record=NONEQ))
    refused(kernel.judge("prs_statement", record={**NONEQ, "does_not_establish": []}), "F-PRS-OBJECT-CLAIM")
    refused(kernel.judge("prs_claim", subject="the motive of the curve"), "F-PRS-OBJECT-CLAIM")
    ok(kernel.judge("prs_claim", subject="diagram"))


@pytest.mark.requirement("GM-MUE-030")
def test_t_prs_005(kernel: KernelProcess) -> None:
    named = ["zeta-numerator-coefficients"]
    cases = {
        "Equality": {"substitute": True, "transport": True, "compare": True, "juxtapose": True},
        "Isomorphism": {"substitute": False, "transport": True, "compare": True, "juxtapose": True},
        "Comparable": {"substitute": False, "transport": False, "compare": True, "juxtapose": True},
        "NonIdentifying": {"substitute": False, "transport": False, "compare": False, "juxtapose": True},
    }
    for strength, allowed in cases.items():
        for kind, yes in allowed.items():
            u = {"kind": kind, "witness": "iso:1", "invariant": "zeta-numerator-coefficients"}
            o = kernel.judge("prs_use", strength=strength, named=named, use=u)
            if yes:
                ok(o)
            else:
                refused(o, "F-PRS-LINK-OVERDRIVEN")
    # §42.8: the first row's agreement does not reach the characteristic polynomial
    refused(
        kernel.judge(
            "prs_use", strength="Comparable", named=named, use={"kind": "compare", "invariant": "frobenius-charpoly"}
        ),
        "F-PRS-LINK-OVERDRIVEN",
    )
    refused(
        kernel.judge("prs_use", strength="Isomorphism", named=named, use={"kind": "transport", "witness": ""}),
        "F-PRS-LINK-OVERDRIVEN",
    )


@pytest.mark.requirement("GM-MUE-039")
def test_t_prs_006(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("prs_classify", record=NONEQ, claimed_non_equivalence=True))
    assert v == {"kind": "NonEquivalence", "level": "Isomorphism"}
    sizes = {**NONEQ, "preservation": None, "level": None, "observable": "matrix size", "location": "degree 1"}
    refused(
        kernel.judge("prs_classify", record=sizes, claimed_non_equivalence=True), "F-PRS-NONEQUIVALENCE-UNWITNESSED"
    )
    v = ok(kernel.judge("prs_classify", record=sizes, claimed_non_equivalence=False))
    assert v == {"kind": "SignatureMismatch", "location": "degree 1"}
    refused(kernel.judge("prs_classify", record={**sizes, "location": ""}), "F-PRS-NONEQUIVALENCE-UNWITNESSED")
    refused(
        kernel.judge("prs_classify", record={**NONEQ, "level": None}, claimed_non_equivalence=True),
        "F-PRS-NONEQUIVALENCE-UNWITNESSED",
    )
    refused(
        kernel.judge("prs_classify", record={**NONEQ, "step_evidence": []}, claimed_non_equivalence=True),
        "F-PRS-NONEQUIVALENCE-UNWITNESSED",
    )


@pytest.mark.requirement("GM-MUE-040")
def test_t_prs_007(kernel: KernelProcess) -> None:
    refused(kernel.judge("prs_failure", family="FAILED", scope="run:1"), "F-PRS-FAILURE-GENERIC")
    ok(kernel.judge("prs_failure", family="operational", scope="run:1 timeout"))
    ok(kernel.judge("prs_failure", family="diagram", scope="diagram:7 malformed"))
    refused(kernel.judge("prs_failure", family="operational", scope=""), "F-PRS-FAILURE-GENERIC")
    for ev in ("empty-candidate-list", "timeout", "unknown", "bound-exhausted"):
        refused(kernel.judge("prs_nonexistence", evidence=ev), "F-PRS-FAILURE-GENERIC")
    ok(kernel.judge("prs_nonexistence", evidence="proof:lean::GaiMua.Universe.Limits.checkRefutation_sound"))
