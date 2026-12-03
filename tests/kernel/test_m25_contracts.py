"""Part VII through the Lean kernel: the bounded and heuristic contracts in the engine ring (D31, M2.5-6).

Every contract returns its class envelope (bounded: bound, residual, precision, ceiling; heuristic: sourced
candidates, budget, trace), at status R, only with what the checker of ring R1 accepted; the prohibited conclusion of
its frozen ledger is refused (the negative control).
"""

from __future__ import annotations

import hashlib
from fractions import Fraction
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


def q(j: Any) -> Fraction:
    return Fraction(j[0], j[1]) if isinstance(j, list) else Fraction(j)


def heuristic(v: dict[str, Any], contract: str) -> list[dict[str, Any]]:
    assert (v["contract"], v["class"], v["status"]) == (contract, "ALG-H", "R")
    assert v["budget"] > 0
    assert v["search_trace"]
    assert all(c["source"] for c in v["candidates"])
    return v["candidates"]


def bounded(v: dict[str, Any], contract: str) -> Any:
    assert (v["contract"], v["class"], v["status"], v["non_promotion_ceiling"]) == (contract, "ALG-B", "R", "R")
    assert v["bound"] > 0
    assert "residual" in v
    assert v["precision"]
    return v["value"]


# ------------------------------------------------------------------------------------------------- ALG-011
NOT_ANTISYMMETRIC = {
    "judgment": "poset",
    "subject": {"objects": [0, 1, 2], "le": [[0, 0], [1, 1], [2, 2], [0, 1], [1, 0], [0, 2]]},
}


@pytest.mark.requirement("GM-ALG-030", "GM-ALG-003")
def test_alg_011(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("failure_minimizer", case=NOT_ANTISYMMETRIC, field="subject.le", budget=20))
    (c,) = heuristic(v, "ALG-011")
    assert c["candidate"]["subject"]["le"] == [[0, 0], [1, 1], [2, 2], [0, 1], [1, 0]]
    assert "mutually comparable" in v["reproduces"]
    small = c["candidate"]
    refused(kernel.judge("poset", subject=small["subject"]), "F-SCH-POSET-VIOLATED")
    good = {"judgment": "poset", "subject": {"objects": [0, 1], "le": [[0, 0], [1, 1], [0, 1]]}}
    refused(kernel.judge("failure_minimizer", case=good, field="subject.le", budget=20), "F-KFC-SHRINK-BROKEN")
    # nothing removable: no improvement
    tight = {"judgment": "poset", "subject": {"objects": [0, 1], "le": [[0, 0], [1, 1], [0, 1], [1, 0]]}}
    refused(kernel.judge("failure_minimizer", case=tight, field="subject.le", budget=20), "F-KFC-SHRINK-BROKEN")
    refused(
        kernel.judge("failure_minimizer", case=NOT_ANTISYMMETRIC, field="subject.le", budget=0), "F-KFC-SHRINK-BROKEN"
    )


# ------------------------------------------------------------------------------------------------- ALG-025
ONE = [[1]]
TRIANGLE = {
    "vertices": [{"id": v, "dim": 1} for v in (0, 1, 2)],
    "edges": [
        {"id": e, "source": s, "target": t, "dim": 1, "restriction_source": ONE, "restriction_target": ONE}
        for e, s, t in (("e01", 0, 1), ("e12", 1, 2), ("e20", 2, 0))
    ],
}


@pytest.mark.requirement("GM-ALG-003")
def test_alg_025(kernel: KernelProcess) -> None:
    cat = [
        {"id": "inert", "rows": [[1, 1, 1]], "parent": "c0"},
        {"id": "weak", "rows": [[1, 0, 0]], "parent": "c0"},
        {"id": "strong", "rows": [[1, -1, 0], [0, 1, -1]], "parent": "c1"},
    ]
    v = ok(kernel.judge("cover_refinement_planner", nerve=TRIANGLE, catalogue=cat, budget=8))
    cands = heuristic(v, "ALG-025")
    assert [c["candidate"]["candidate"] for c in cands] == ["strong", "weak"]
    assert cands[0]["candidate"]["parent"] == "c1"
    assert "unverified" in v["claimed_digest"]
    for claim in ("ObstructionRemoved", "Recertified", "RepairedProof"):
        refused(
            kernel.judge("cover_refinement_planner", nerve=TRIANGLE, catalogue=cat, budget=8, claim=claim),
            "F-SIT-REFINEMENT-AS-REPAIR",
        )


# ------------------------------------------------------------------------------------------------- ALG-026
DIAMOND = {"objects": [0, 1, 2, 3], "le": [[0, 0], [1, 1], [2, 2], [3, 3], [0, 1], [0, 2], [0, 3], [1, 3], [2, 3]]}


@pytest.mark.requirement("GM-ALG-002")
def test_alg_026(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("hypercover_obligations", poset=DIAMOND, object=3, cover=[1, 2], degree=1, resource_bound=10))
    obs = bounded(v, "ALG-026")
    assert [o["degree"] for o in obs] == [0, 0, 1, 1, 1]
    assert {(tuple(o["members"]), o["matching_object"]) for o in obs if o["degree"] == 1} == {
        ((1, 1), 1),
        ((1, 2), 0),
        ((2, 2), 2),
    }
    assert v["residual"]["open"] == "every degree above 1"
    t = ok(kernel.judge("hypercover_obligations", poset=DIAMOND, object=3, cover=[1, 2], degree=1, resource_bound=3))
    assert (t["residual"]["truncated"], t["residual"]["retained_prefix"]) == (True, 3)
    refused(
        kernel.judge("hypercover_obligations", poset=DIAMOND, object=3, cover=[1, 2], degree=1, resource_bound=0),
        "F-ALG-BOUND-ABSENT",
    )
    refused(
        kernel.judge("hypercover_obligations", poset=DIAMOND, object=1, cover=[2], degree=1, resource_bound=9),
        "F-SIT-SITE-UNCONSTRUCTED",
    )
    for claim, code in (
        ("Hypercover", "F-SIT-PREFIX-AS-HYPERCOVER"),
        ("Hyperdescent", "F-SIT-DEGREE-ZERO-AS-HYPERDESCENT"),
    ):
        refused(
            kernel.judge(
                "hypercover_obligations", poset=DIAMOND, object=3, cover=[1, 2], degree=1, resource_bound=9, claim=claim
            ),
            code,
        )


# ------------------------------------------------------------------------------------------------- ALG-048
@pytest.mark.requirement("GM-ALG-002")
def test_alg_048(kernel: KernelProcess) -> None:
    query = {"betti": [1, 2, 1], "frobenius": [1, -3, 5]}
    lib = [
        {"id": "near", "signature": {"betti": [1, 2, 1], "frobenius": [1, -3, 4]}},
        {"id": "far", "signature": {"betti": [1, 0, 1], "frobenius": [1, 0, 0]}},
        {"id": "partial", "signature": {"betti": [1, 2, 1]}},
    ]
    v = ok(kernel.judge("signature_matcher", query=query, library=lib, tolerance=1, bound=3))
    rows = {r["id"]: r for r in bounded(v, "ALG-048")}
    assert set(rows) == {"near", "far"}
    assert q(rows["near"]["residuals"]["frobenius"]) == 1
    assert rows["near"]["within_tolerance"] is True
    assert q(rows["far"]["score"]) == -10
    assert v["residual"]["missing_channel"] == ["partial"]
    for claim in ("Equivalent", "CommonMotive"):
        refused(
            kernel.judge("signature_matcher", query=query, library=lib, tolerance=1, bound=3, claim=claim),
            "F-MOT-SCORE-AS-SAMENESS",
        )


# ------------------------------------------------------------------------------------------------- ALG-049
BRIDGES = [
    {"from": "X", "to": "Y", "theorem": "T1", "source": "[S01, p. 1]", "hypotheses": ["h1"], "strength": "iso"},
    {"from": "Y", "to": "Z", "theorem": "T2", "source": "[S01, p. 2]", "hypotheses": ["h2"], "strength": "inj"},
    {"from": "X", "to": "W", "theorem": "T3", "source": "[S01, p. 3]", "hypotheses": [], "strength": "map"},
]


@pytest.mark.requirement("GM-ALG-003")
def test_alg_049(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("bridge_plan", library=BRIDGES, **{"from": "X"}, to="Z", budget=4))
    (c,) = heuristic(v, "ALG-049")
    plan = c["candidate"]
    assert plan == {"status": "R", "comparisons": ["T1", "T2"], "strengths": ["iso", "inj"], "hypotheses": ["h1", "h2"]}
    assert isinstance(kernel.judge("record", shape="BridgePlan", subject=plan), outcome.Success)
    none = ok(kernel.judge("bridge_plan", library=BRIDGES, **{"from": "Z"}, to="X", budget=4))
    assert none["result"] == "NoCandidate"
    refused(
        kernel.judge("bridge_plan", library=BRIDGES, **{"from": "X"}, to="Z", budget=4, claim="ConstructedBridge"),
        "F-MOT-PLAN-AS-BRIDGE",
    )


# ------------------------------------------------------------------------------------------------- ALG-053
@pytest.mark.requirement("GM-ALG-077", "GM-ALG-003")
def test_alg_053(kernel: KernelProcess) -> None:
    # E_a = Q^1 → E_b = Q^2 → E_c = Q^1 with d_out = (1 1): the candidates are ±(1, -1)
    v = ok(kernel.judge("differential_candidates", source_dim=1, target_dim=2, outgoing=[[1, 1]], budget=9))
    cands = [c["candidate"] for c in heuristic(v, "ALG-053")]
    assert sorted(cands) == [[[-1], [1]], [[1], [-1]]]
    for claim in ("TrueDifferential", "ModelConsensus"):
        refused(
            kernel.judge(
                "differential_candidates", source_dim=1, target_dim=2, outgoing=[[1, 1]], budget=9, claim=claim
            ),
            "F-HAP-CONSENSUS-AS-TRUTH",
        )
    refused(
        kernel.judge("differential_candidates", source_dim=1, target_dim=2, outgoing=[[1, 1]], budget=0),
        "F-ALG-TERMINATION-ABSENT",
    )


# ------------------------------------------------------------------------------------------------- ALG-063
def inp(v: int, p: int) -> dict[str, Any]:
    return {"op": "input", "valuation": v, "precision": p}


@pytest.mark.requirement("GM-ALG-083", "GM-ALG-002")
def test_alg_063(kernel: KernelProcess) -> None:
    e = {
        "op": "add",
        "left": {"op": "mul", "left": inp(1, 10), "right": inp(2, 8)},
        "right": {"op": "neg", "arg": inp(4, 9)},
    }
    v = ok(kernel.judge("valuation_propagator", expression=e, bound=8))
    val = bounded(v, "ALG-063")
    # v(xy) ≥ 3 with precision min(10 + 2, 8 + 1) = 9; the sum: v ≥ min(3, 4) = 3, precision min(9, 9) = 9
    assert (val["valuation_at_least"], val["absolute_precision"]) == (3, 9)
    refused(kernel.judge("valuation_propagator", expression=e, bound=8, point_estimate=True), "F-HAP-POINT-ESTIMATE")
    lost = {"op": "mul", "left": inp(5, 6), "right": inp(5, 6)}  # v ≥ 10, precision 11: kept
    assert (
        bounded(ok(kernel.judge("valuation_propagator", expression=lost, bound=8)), "ALG-063")["valuation_at_least"]
        == 10
    )
    lost2 = {"op": "add", "left": inp(5, 4), "right": inp(6, 9)}  # v ≥ 5 beyond precision 4
    refused(kernel.judge("valuation_propagator", expression=lost2, bound=8), "F-HAP-PRECISION-ABSENT")
    refused(
        kernel.judge("valuation_propagator", expression={"op": "exp", "arg": inp(1, 2)}, bound=8),
        "F-HAP-PRECISION-ABSENT",
    )


# ------------------------------------------------------------------------------------------------- ALG-066
@pytest.mark.requirement("GM-ALG-002")
def test_alg_066(kernel: KernelProcess) -> None:
    ch = {"etale": 2, "deRham": 2, "crystalline": 2}
    a = {"from": "etale", "to": "deRham", "map": [[1, 0], [0, 2]], "hypotheses": ["smooth proper"]}
    b = {"from": "deRham", "to": "crystalline", "map": [[1, 1], [0, 1]], "hypotheses": ["good reduction"]}
    c = {
        "from": "etale",
        "to": "crystalline",
        "map": [[1, 2], [0, 2]],
        "hypotheses": ["smooth proper", "good reduction"],
    }
    v = ok(kernel.judge("comparison_fan", channels=ch, comparisons=[a, b, c], bound=4))
    val = bounded(v, "ALG-066")
    assert val["faces_checked"] == 1
    assert {e["status"] for e in val["edges"]} == {"Conditional"}
    bad = {**c, "map": [[1, 0], [0, 2]]}
    refused(
        kernel.judge("comparison_fan", channels=ch, comparisons=[a, b, bad], bound=4), "F-MOT-SHAPE-AS-COMPATIBILITY"
    )
    refused(
        kernel.judge("comparison_fan", channels=ch, comparisons=[{**a, "hypotheses": []}], bound=4),
        "F-HAP-EDGE-DISCHARGED",
    )
    refused(
        kernel.judge("comparison_fan", channels=ch, comparisons=[a], bound=4, claim="Unconditional"),
        "F-HAP-EDGE-DISCHARGED",
    )


# ------------------------------------------------------------------------------------------------- ALG-095
CORPUS = [
    {"id": "d1", "tokens": ["for", "all", "x", "exists", "y"]},
    {"id": "d2", "tokens": ["exists", "y", "such", "that"]},
    {"id": "d3", "tokens": ["for", "all", "z"]},
]


@pytest.mark.requirement("GM-ALG-003")
def test_alg_095(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("motif_miner", corpus=CORPUS, length=2, min_support=2, budget=50))
    cands = heuristic(v, "ALG-095")
    motifs = {tuple(c["candidate"]["motif"]): c["candidate"] for c in cands}
    assert set(motifs) == {("for", "all"), ("exists", "y")}
    assert motifs[("exists", "y")]["spans"] == [{"document": "d1", "offset": 3}, {"document": "d2", "offset": 0}]
    # proposals from outside: one hides the occurrence in d2, one invents a span, one is exact
    hidden = {"motif": ["exists", "y"], "support": 1, "spans": [{"document": "d1", "offset": 3}]}
    invented = {
        "motif": ["for", "all"],
        "support": 2,
        "spans": [{"document": "d1", "offset": 0}, {"document": "d2", "offset": 0}],
    }
    exact = {"motif": ["all", "x"], "support": 1, "spans": [{"document": "d1", "offset": 1}]}
    v = ok(
        kernel.judge(
            "motif_miner", corpus=CORPUS, length=2, min_support=2, budget=50, proposed=[hidden, invented, exact]
        )
    )
    assert v["rejected_proposals"] == [["exists", "y"], ["for", "all"]]
    assert ["all", "x"] in [c["candidate"]["motif"] for c in heuristic(v, "ALG-095")]
    for claim in ("Important", "True"):
        refused(
            kernel.judge("motif_miner", corpus=CORPUS, length=2, min_support=2, budget=50, claim=claim),
            "F-DER-FREQUENCY-AS-STATUS",
        )


# ------------------------------------------------------------------------------------------------- ALG-113, 125
CARDS = [
    {
        "name": "cyclic_of_prime",
        "conclusion": "cyclic",
        "hypotheses": ["group", "prime_order"],
        "source": "[S01, p. 4]",
    },
    {"name": "abelian_of_cyclic", "conclusion": "abelian", "hypotheses": ["cyclic"], "source": "[S01, p. 5]"},
    {"name": "cyclic_of_gen", "conclusion": "cyclic", "hypotheses": ["generator"], "source": "[S01, p. 6]"},
    {"name": "group_axiom", "conclusion": "group", "hypotheses": [], "source": "[S01, p. 1]"},
]


@pytest.mark.requirement("GM-ALG-003")
def test_alg_113(kernel: KernelProcess) -> None:
    v = ok(
        kernel.judge(
            "type_directed_retriever", goal="cyclic", available=["group", "prime_order"], corpus=CARDS, budget=10
        )
    )
    cands = heuristic(v, "ALG-113")
    assert [c["candidate"]["theorem"] for c in cands] == ["cyclic_of_prime", "cyclic_of_gen"]
    assert cands[1]["candidate"]["open_hypotheses"] == ["generator"]
    refused(
        kernel.judge("type_directed_retriever", goal="cyclic", available=[], corpus=CARDS, budget=10, claim="Evidence"),
        "F-DER-SEARCH-AS-EVIDENCE",
    )


@pytest.mark.requirement("GM-ALG-134", "GM-ALG-003")
def test_alg_125(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("strategy_graph", goal="abelian", library=CARDS, budget=4))
    (c,) = heuristic(v, "ALG-125")
    g = c["candidate"]
    assert {"goal": "abelian", "theorem": "abelian_of_cyclic"} in g["edges"]
    assert set(g["missing_bridges"]) == {"prime_order", "generator"}
    refused(
        kernel.judge("strategy_graph", goal="abelian", library=CARDS, budget=4, claim="Proof"),
        "F-DER-STRATEGY-AS-PROOF",
    )


# ------------------------------------------------------------------------------------------------- ALG-119
@pytest.mark.requirement("GM-ALG-128", "GM-ALG-003")
def test_alg_119(kernel: KernelProcess) -> None:
    cand = {"name": "C", "tokens": ["every", "group", "of", "prime", "order", "is", "cyclic"]}
    corpus = [
        {"name": "A", "tokens": ["every", "group", "of", "prime", "order", "is", "cyclic"], "source": "s1"},
        {"name": "B", "tokens": ["a", "field", "has", "no", "zero", "divisors"], "source": "s2"},
    ]
    v = ok(kernel.judge("novelty_analyzer", candidate=cand, corpus=corpus, budget=10))
    cands = heuristic(v, "ALG-119")
    assert cands[0]["candidate"]["match"] == "A"
    assert q(cands[0]["candidate"]["similarity"]) == 1
    assert len(cands[0]["candidate"]["equivalence_obligations"]) == 3
    for claim in ("Equivalent", "Duplicate", "Novel"):
        refused(
            kernel.judge("novelty_analyzer", candidate=cand, corpus=corpus, budget=10, claim=claim),
            "F-DER-SIMILARITY-AS-EQUIVALENCE",
        )


# ------------------------------------------------------------------------------------------------- ALG-114, 116
@pytest.mark.requirement("GM-ALG-124", "GM-ALG-003")
def test_alg_114(kernel: KernelProcess) -> None:
    st = "2 + 2 = 4 ∧ True"
    v = ok(
        kernel.judge("proof_search", statement=st, tactics=["exact rfl", "decide", "simp"], budget=3, heartbeats=200000)
    )
    (c,) = heuristic(v, "ALG-114")
    assert c["candidate"]["proof"] == "by decide"
    assert c["candidate"]["statement_sha256"] == hashlib.sha256(st.encode()).hexdigest()
    assert c["candidate"]["receipt"].startswith("none")
    replay = kernel.call("check", {"statement": st, "proof": c["candidate"]["proof"], "heartbeats": 200000})
    assert isinstance(replay.outcome, outcome.Success)  # the candidate, replayed by the kernel's own `check`
    refused(
        kernel.judge("proof_search", statement=st, tactics=["decide"], budget=3, heartbeats=200000, issue_receipt=True),
        "F-DER-SELF-CERTIFIED",
    )
    none = ok(kernel.judge("proof_search", statement="False", tactics=["decide", "simp"], budget=2, heartbeats=100000))
    assert none["result"] == "NoCandidate"


@pytest.mark.requirement("GM-ALG-125", "GM-ALG-003")
def test_alg_116(kernel: KernelProcess) -> None:
    st = "∀ n : Nat, n + 0 = n"
    h = hashlib.sha256(st.encode()).hexdigest()
    v = ok(
        kernel.judge(
            "proof_repair",
            statement=st,
            target_sha256=h,
            failing_proof="by intro n; rfl; rfl",
            edits=["intro n; exact rfl", "simp"],
            budget=2,
            heartbeats=200000,
        )
    )
    (c,) = heuristic(v, "ALG-116")
    assert c["candidate"]["proof"] == "by intro n; exact rfl"
    easier = "True"
    refused(
        kernel.judge(
            "proof_repair",
            statement=easier,
            target_sha256=h,
            failing_proof="by rfl",
            edits=["trivial"],
            budget=1,
            heartbeats=200000,
        ),
        "F-DER-TARGET-MOVED",
    )
