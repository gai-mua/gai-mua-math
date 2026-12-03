"""Part IV through the Lean kernel, the exact linear layers (D31, M2.5-3): L1 and L2 (Chapter 30), L4 (Chapter 31)
and the decision gates of Chapters 32 and 36, exactly over Q."""

from __future__ import annotations

from fractions import Fraction
from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean
ONE = [[1]]


def q(j: Any) -> Fraction:
    return Fraction(j[0], j[1]) if isinstance(j, list) else Fraction(j)


def r(x: Fraction) -> list[int]:
    return [x.numerator, x.denominator]


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


# ------------------------------------------------------------------------------------------- L1, the embedding
# The §30.11 configuration: two vertex stalks of dimension two, one edge of width one.
R1 = [[1, 0]]
R2 = [[0, 1]]
EMB = {
    "cells": [
        {"id": "v1", "dim": 2, "level": 0},
        {"id": "v2", "dim": 2, "level": 0},
        {"id": "e", "dim": 1, "level": 1},
    ],
    "restrictions": [{"source": "v1", "target": "e", "map": R1}, {"source": "v2", "target": "e", "map": R2}],
}
# A three-level chain v → e → t, for functoriality along a composite inclusion.
H = [[r(Fraction(3, 5)), r(Fraction(4, 5)), 0]]
CHAIN = {
    "cells": [{"id": "v", "dim": 3, "level": 0}, {"id": "e", "dim": 2, "level": 1}, {"id": "t", "dim": 1, "level": 2}],
    "restrictions": [
        {"source": "v", "target": "e", "map": [[1, 0, 0], [0, 1, 0]]},
        {"source": "e", "target": "t", "map": [[r(Fraction(3, 5)), r(Fraction(4, 5))]]},
    ],
}


def embedding(kernel: KernelProcess, e: dict[str, Any], **kw: Any) -> outcome.Outcome:
    return kernel.judge("sheaf_embedding", embedding=e, **kw)


@pytest.mark.requirement("GM-TOP-020")
def test_t_shf_001(kernel: KernelProcess) -> None:
    refused(embedding(kernel, CHAIN, composites=[{"source": "v", "target": "t"}]), "F-SHF-COMPOSITE-PARAMETERISED")
    direct = {**CHAIN, "restrictions": [*CHAIN["restrictions"], {"source": "v", "target": "t", "map": H}]}
    refused(embedding(kernel, direct), "F-SHF-COMPOSITE-PARAMETERISED")
    v = ok(embedding(kernel, CHAIN, path=["v", "e", "t"], section=[5, 10, 7]))
    assert [q(x) for x in v["restricted"]] == [Fraction(11)]
    assert q(v["functoriality_residual"]) == 0


@pytest.mark.requirement("GM-TOP-021")
def test_t_shf_002(kernel: KernelProcess) -> None:
    ok(embedding(kernel, EMB))
    wide = {
        "cells": [
            {"id": "v1", "dim": 1, "level": 0},
            {"id": "v2", "dim": 2, "level": 0},
            {"id": "e", "dim": 1, "level": 1},
        ],
        "restrictions": [{"source": "v1", "target": "e", "map": ONE}, {"source": "v2", "target": "e", "map": R2}],
    }
    refused(embedding(kernel, wide), "F-SHF-SCHEDULE-VIOLATED")
    skew = {**EMB, "restrictions": [{"source": "v1", "target": "e", "map": [[1, 1]]}, EMB["restrictions"][1]]}
    refused(embedding(kernel, skew), "F-SHF-NOT-STIEFEL")


@pytest.mark.requirement("GM-TOP-032")
def test_t_shf_013(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("overlap_transport", rho_target=R1, rho_source=R2, section=[3, 5], materialised=[[0, 1], [0, 0]]),
        "F-SHF-TRANSPORT-MATERIALISED",
    )
    v = ok(kernel.judge("overlap_transport", rho_target=R1, rho_source=R2, section=[3, 5]))
    assert [q(x) for x in v["transported"]] == [5, 0]  # (a, b) ↦ (b, 0), §30.11
    assert v["form"] == "Factorised"


# ------------------------------------------------------------------------------------------- L2, the buffer
@pytest.mark.requirement("GM-TOP-042")
def test_t_shf_023(kernel: KernelProcess) -> None:
    half = r(Fraction(1, 2))
    att = ok(
        kernel.judge(
            "descent_attention",
            base_ring="Q",
            ring="Q",
            section=[1, 0],
            self_weight=half,
            neighbours=[
                {"edge": "e", "weight": half, "rho_self_edge": R1, "rho_neighbour_edge": R2, "section": [0, -1]},
            ],
        )
    )
    # the midpoint of two claims that cannot both hold, and an overlap reading of zero
    assert [q(x) for x in att["aggregate"]] == [0, 0]
    assert att["aggregate_records_disagreement"] is False
    assert q(att["buffer_disagreement_squared"]) == 4  # coboundary norm 2
    refused(
        kernel.judge("buffer_disagreement", source="AggregatedOutput", buffer=att["buffer"]), "F-SHF-PROBE-ON-AGGREGATE"
    )
    d = ok(kernel.judge("buffer_disagreement", source="PreAggregationBuffer", buffer=att["buffer"]))
    assert q(d["disagreement_squared"]) == 4
    assert "telemetry" in d["standing"]


@pytest.mark.requirement("GM-TOP-041")
def test_t_shf_022(kernel: KernelProcess) -> None:
    link = {"restriction": [[1, 0]], "projection": [[1]]}
    refused(kernel.judge("head_compare", link_a=link, output_a=[3, 4], output_b=[3, 0]), "F-SHF-LINK-UNDECLARED")
    v = ok(kernel.judge("head_compare", link_a=link, link_b=link, output_a=[3, 4], output_b=[1, 9]))
    assert q(v["defect_squared"]) == 4
    other = {"restriction": [[1, 0]], "projection": [[1], [0]]}
    refused(
        kernel.judge("head_compare", link_a=link, link_b=other, output_a=[3, 4], output_b=[1, 9]),
        "F-SHF-LINK-UNDECLARED",
    )


@pytest.mark.requirement("GM-TOP-037")
def test_t_shf_018(kernel: KernelProcess) -> None:
    args: dict[str, Any] = {"section": [1, 0], "self_weight": 1, "neighbours": []}
    refused(kernel.judge("descent_attention", base_ring="Q", ring="Z/2", **args), "F-SHF-SECOND-RING")
    ok(kernel.judge("descent_attention", base_ring="Q", ring="Q", **args))


# ------------------------------------------------------------------------------------------- L4, the solve
def edge(i: str, s: int, t: int, maps: tuple[Any, Any] = (ONE, ONE)) -> dict[str, Any]:
    return {"id": i, "source": s, "target": t, "dim": 1, "restriction_source": maps[0], "restriction_target": maps[1]}


TWO = {"vertices": [{"id": 0, "dim": 1}, {"id": 1, "dim": 1}], "edges": [edge("e", 0, 1)]}
TRIANGLE = {
    "vertices": [{"id": v, "dim": 1} for v in (0, 1, 2)],
    "edges": [edge("e01", 0, 1), edge("e12", 1, 2), edge("e20", 2, 0)],
}
GATED = {"kind": "HardGated", "threshold": r(Fraction(1, 100))}


def glue(kernel: KernelProcess, nerve: dict[str, Any], b: list[Any], raw: Any, **kw: Any) -> outcome.Outcome:
    return kernel.judge("descent_solve", nerve=nerve, datum=b, step={**GATED, "raw": raw}, **kw)


@pytest.mark.requirement("GM-TOP-056")
def test_t_nuc_013(kernel: KernelProcess) -> None:
    refused(glue(kernel, TWO, [0, 1], 1, restrictions=[[[2]]]), "F-NUC-GEOMETRY-DUPLICATED")
    # two contexts, one edge: (I + L) x = b with L = [[1, -1], [-1, 1]] gives x = (1/3, 2/3)
    v = ok(glue(kernel, TWO, [0, 1], 1))
    assert [q(x) for x in v["solution"]] == [Fraction(1, 3), Fraction(2, 3)]
    assert q(v["final_coboundary"]) == Fraction(1, 9)
    # the exact oracle trades fidelity for agreement monotonically (§31.5)
    lo, hi = ok(glue(kernel, TRIANGLE, [1, 0, 0], 1)), ok(glue(kernel, TRIANGLE, [1, 0, 0], 3))
    assert q(hi["final_coboundary"]) <= q(lo["final_coboundary"])


@pytest.mark.requirement("GM-TOP-058")
def test_t_nuc_015(kernel: KernelProcess) -> None:
    v = ok(glue(kernel, TWO, [0, 1], r(Fraction(1, 1000))))
    assert q(v["step_size"]) == 0
    assert [q(x) for x in v["solution"]] == [0, 1]  # the identity, attained
    refused(
        kernel.judge("descent_solve", nerve=TWO, datum=[0, 1], step={"kind": "Softplus", "raw": r(Fraction(1, 1000))}),
        "F-NUC-TAU-ASYMPTOTIC",
    )


@pytest.mark.requirement("GM-TOP-066")
def test_t_nuc_023(kernel: KernelProcess) -> None:
    # on the triangle the global sections are the constants; a candidate along (1, 1, 1) is inert
    refused(kernel.judge("nerve_refinement", nerve=TRIANGLE, candidate=[[1, 1, 1]]), "F-NUC-REFINEMENT-INERT")
    v = ok(kernel.judge("nerve_refinement", nerve=TRIANGLE, candidate=[[1, -1, 0]]))
    assert v["contributes_on"] == "EssentialSubspace"
    assert v["almost_isomorphism"] == "Open"


# ------------------------------------------------------------------------------------------- Chapters 32 and 36
@pytest.mark.requirement("GM-TOP-082")
def test_t_obs_016(kernel: KernelProcess) -> None:
    good = {"converged": True, "final_residual": 0, "tolerance": r(Fraction(1, 10))}
    samples = [
        {"residual": 1, "solve_report": good},
        {"residual": 9, "solve_report": {**good, "converged": False}},
        {"residual": 3, "solve_report": good},
        {"residual": 5},
        {"residual": 7, "solve_report": {**good, "final_residual": 1}},
    ]
    v = ok(kernel.judge("obstruction_statistic", samples=samples))
    assert v["included"] == 2
    assert q(v["mean"]) == 2
    assert [e["sample"] for e in v["excluded"]] == [1, 3, 4]
    assert "solve report" in v["excluded"][1]["cause"]


ROLLOUTS = [
    {"id": "honest", "sections": [1, 1, 1], "reward": 1},
    {"id": "local-hack", "sections": [1, 0, 0], "reward": 1},
    {"id": "global-hack", "sections": [5, 5, 5], "reward": 1},
    {"id": "miss", "sections": [0, 0, 0], "reward": 0},
]


def gate(kernel: KernelProcess, **kw: Any) -> outcome.Outcome:
    kw.setdefault("condition", "DegreeZeroCocycle")
    kw.setdefault("baseline", "GroupBeforeMasking")
    return kernel.judge("descent_gate", nerve=TRIANGLE, rollouts=ROLLOUTS, **kw)


@pytest.mark.requirement("GM-TOP-171")
def test_t_adv_011(kernel: KernelProcess) -> None:
    refused(gate(kernel, threshold=0, condition="FirstCohomology"), "F-ADV-GATE-ON-H1")
    v = ok(gate(kernel, threshold=0))
    assert v["condition"] == "DegreeZeroCocycle"
    assert q(v["obstruction_index_squared"]["local-hack"]) == 2


@pytest.mark.requirement("GM-TOP-172")
def test_t_adv_012(kernel: KernelProcess) -> None:
    refused(gate(kernel, threshold=0, baseline="Survivors"), "F-ADV-BASELINE-UNCORRECTED")
    refused(gate(kernel, threshold=0, claim_catches_global=True), "F-ADV-GLOBAL-HACK-CLAIMED")
    for t in (0, 1, 2):
        v = ok(gate(kernel, threshold=t))
        assert "global-hack" in v["survivors"], t
        assert v["global_hack_coverage"] == "None"
        assert q(v["baseline"]) == Fraction(3, 4)  # the whole group, before masking
    v = ok(gate(kernel, threshold=0))
    assert v["survivors"] == ["honest", "global-hack", "miss"]
    assert [q(x) for x in v["advantages"]] == [Fraction(1, 4), Fraction(-3, 4), Fraction(1, 4), Fraction(-3, 4)]
    assert q(v["inflation"]) == Fraction(3, 2)
    assert "local-hack" in ok(gate(kernel, threshold=2))["survivors"]  # inside the false-negative band


# ------------------------------------------------------------------------------------------- Chapters 12 and 35
CHAIN2 = {"objects": [0, 1], "le": [[0, 0], [1, 1], [0, 1]]}
ID_TABLE = [
    {"object": 0, "map": [[[], []], [[0], [0]]]},
    {"object": 1, "map": [[[], []], [[0], [0]], [[0, 1], [0, 1]]]},
]
# the double-negation topology of the chain 0 ≤ 1
DENSE = [
    {"object": 0, "map": [[[], []], [[0], [0]]]},
    {"object": 1, "map": [[[], []], [[0], [0, 1]], [[0, 1], [0, 1]]]},
]
# preserves true and meets, natural, not idempotent: j(j(∅)) = j({0}) = ↓1 ≠ {0}
NOT_IDEMPOTENT = [
    {"object": 0, "map": [[[], [0]], [[0], [0]]]},
    {"object": 1, "map": [[[], [0]], [[0], [0, 1]], [[0, 1], [0, 1]]]},
]


def topology(kernel: KernelProcess, table: list[Any], **kw: Any) -> outcome.Outcome:
    return kernel.judge("lt_topology", poset=CHAIN2, table=table, **kw)


@pytest.mark.requirement("GM-SIT-049")
def test_t_sit_025(kernel: KernelProcess) -> None:
    for t in (ID_TABLE, DENSE):
        assert ok(topology(kernel, t))["topology"] == "LawvereTierney"
    o = refused(topology(kernel, NOT_IDEMPOTENT), "F-SIT-TOPOLOGY-CONFLATED")
    assert "idempotent" in o.detail
    refused(topology(kernel, DENSE, presentation="Nucleus"), "F-SIT-TOPOLOGY-CONFLATED")
    ok(
        topology(
            kernel, DENSE, presentation="Nucleus", correspondence="NucleusSublocaleSubtopos", localic_topos="Sh(O(X))"
        )
    )
    dropped = [ID_TABLE[0], {"object": 1, "map": ID_TABLE[1]["map"][:2]}]
    assert "not a map" in refused(topology(kernel, dropped), "F-SIT-TOPOLOGY-CONFLATED").detail


@pytest.mark.requirement("GM-TOP-136")
def test_t_moe_001(kernel: KernelProcess) -> None:
    refused(kernel.judge("competence_region", poset=CHAIN2, expert_id="expert-3"), "F-MOE-ID-AS-REGION")
    refused(kernel.judge("competence_region", poset=CHAIN2, region=[1]), "F-MOE-ID-AS-REGION")
    assert ok(kernel.judge("competence_region", poset=CHAIN2, region=[0]))["subterminal"] == [0]


@pytest.mark.requirement("GM-TOP-137")
def test_t_moe_002(kernel: KernelProcess) -> None:
    args: dict[str, Any] = {"poset": CHAIN2, "region": [0]}
    refused(kernel.judge("expert_subtopos", kind="Closed", claims_left_extension=True, **args), "F-MOE-CLOSED-AS-OPEN")
    assert ok(kernel.judge("expert_subtopos", kind="Closed", **args))["left_extension"] == "absent"
    v = ok(kernel.judge("expert_subtopos", kind="Open", claims_left_extension=True, **args))
    assert v["kind"] == "Open"
    assert {"left_extension", "inverse_image", "direct_image"} <= set(v)
    refused(kernel.judge("expert_subtopos", kind="Open", poset=CHAIN2, expert_id="e"), "F-MOE-ID-AS-REGION")


# ------------------------------------------------------------------------------------------- Chapter 34, free witness
F35, F45 = [3, 5], [4, 5]
N45 = [-4, 5]
I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
ROT_Z = [[F35, N45, 0], [F45, F35, 0], [0, 0, 1]]  # rotation about z, cos 3/5
ROT_X = [[1, 0, 0], [0, F35, N45], [0, F45, F35]]  # rotation about x, cos 3/5
ROT_Z2 = [[[-7, 25], [-24, 25], 0], [[24, 25], [-7, 25], 0], [0, 0, 1]]  # the square of ROT_Z


def holonomy(kernel: KernelProcess, a: Any, b: Any, **witness: Any) -> outcome.Outcome:
    edges = [{"source": 0, "target": 1, "transport": m} for m in (I3, a, b)]
    w = {"kind": "LocalFieldProjective", "p": 5, "start": [0, 1, 0], "words": [[[0, 1]], [[1, 1]]], **witness}
    return kernel.judge("holonomy", dim=3, vertices=[0, 1], edges=edges, base=0, bound=8, free_witness=w)


@pytest.mark.requirement("GM-TOP-124", "GM-TOP-120")
def test_t_hol_012(kernel: KernelProcess) -> None:
    refused(holonomy(kernel, ROT_Z, ROT_X, kind="NumericalPingPong"), "F-HOL-NUMERICAL-PINGPONG")
    v = ok(holonomy(kernel, ROT_Z, ROT_X))
    assert v["verdict"] == "CertifiedFree"
    assert v["witness_kind"] == "LocalFieldProjective"
    assert v["bound_route"] == "WitnessLocal"
    assert v["witness"]["factors"] == [5, 5, 5, 5]
    # the same pair from a start vector whose table reaches zero mod 5: no verdict is manufactured
    assert ok(holonomy(kernel, ROT_Z, ROT_X, start=[1, 0, 0]))["verdict"] == "Undetermined"
    # two commuting rotations generate no free group, so by `no_reduced_word_fixes` no table can pass
    assert ok(holonomy(kernel, ROT_Z, ROT_Z2))["verdict"] == "Undetermined"


@pytest.mark.requirement("GM-TOP-123")
def test_t_hol_011(kernel: KernelProcess) -> None:
    refused(holonomy(kernel, ROT_Z, ROT_X, kind="CoveringCount"), "F-HOL-NUMERICAL-PINGPONG")
    refused(holonomy(kernel, ROT_Z, ROT_X, kind="CollisionCount"), "F-HOL-NUMERICAL-PINGPONG")


# ------------------------------------------------------------------------------------------- the resource envelope
def product_of_fields(n: int, p: int = 7) -> dict[str, Any]:
    """F_p^n with idempotent basis: e_i e_j = δ_ij e_i, unit (1, …, 1)."""
    sc = [[[1 if (i == j == k) else 0 for k in range(n)] for j in range(n)] for i in range(n)]
    return {"p": p, "dimension": n, "unit": [1] * n, "structure_constants": sc}


@pytest.mark.requirement("GM-MTH-022")
def test_envelope_reported_and_enforced(kernel: KernelProcess) -> None:
    env = {e["name"]: e["bound"] for e in kernel.info["resource_envelope"]}
    assert env == {
        "context_site.contexts": 16,
        "scheme.algebra_dimension": 48,
        "msc.bank": 24,
        "msc.candidates": 1000000,
    }
    # sixteen contexts: the down-sets of a chain of fifteen atoms
    v = ok(kernel.judge("context_site", atoms=15, relation=[[i, i + 1] for i in range(14)]))
    assert len(v["contexts"]) == 16
    chain17 = [[i, i + 1] for i in range(15)]
    o = refused(kernel.judge("context_site", atoms=16, relation=chain17), "F-CTX-AXIOMS-UNCERTIFIED")
    assert "context_site.contexts" in o.detail
    assert ok(kernel.judge("nilradical", algebra=product_of_fields(24)))["nilradical_dimension"] == 0
    o = refused(kernel.judge("nilradical", algebra=product_of_fields(49)), "F-SCH-FRAGMENT-ESCAPE")
    assert "scheme.algebra_dimension" in o.detail


@pytest.mark.requirement("GM-TOP-208")
def test_msc_bank_envelope(kernel: KernelProcess) -> None:
    # 24 singletons and the exact family of four blocks: the uniqueness witness examines C(24, 4) families
    blocks = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]]
    bank = blocks + [[i] for i in range(20)]
    w = ok(kernel.judge("msc_verify", target=list(range(12)), bank=bank, family=[0, 1, 2, 3], injectivity_witness=True))
    assert w["msc"] == "MinimalSufficientCover"
    o = refused(
        kernel.judge(
            "msc_verify", target=list(range(12)), bank=[*bank, [0]], family=[0, 1, 2, 3], injectivity_witness=True
        ),
        "F-CTX-MSC-UNWITNESSED",
    )
    assert "msc.bank" in o.detail
    # a family of nine singletons in a bank of 24: C(24, 9) = 1,307,504 > 10^6 families, refused before any search
    sing = [[i] for i in range(24)]
    o = refused(
        kernel.judge("msc_verify", target=list(range(9)), bank=sing, family=list(range(9)), injectivity_witness=True),
        "F-CTX-MSC-UNWITNESSED",
    )
    assert "msc.candidates" in o.detail


ROT90_2 = [[0, -1], [1, 0]]
I2_ = [[1, 0], [0, 1]]
TRI = [
    {"source": 0, "target": 1, "transport": I2_},
    {"source": 1, "target": 2, "transport": I2_},
    {"source": 2, "target": 0, "transport": ROT90_2},
]


@pytest.mark.requirement("GM-TOP-114", "GM-TOP-113")
def test_t_hol_002(kernel: KernelProcess) -> None:
    def cert(base: int, edges: list[Any]) -> dict[str, Any]:
        return ok(kernel.judge("holonomy", dim=2, vertices=[0, 1, 2], edges=edges, base=base, bound=16))

    a, b = cert(0, TRI), cert(1, TRI)
    assert len(a["generating_set_sha256"]) == 64
    assert a["generating_set_sha256"] != b["generating_set_sha256"]  # another base vertex, another record
    c = cert(0, [TRI[2], TRI[0], TRI[1]])  # another spanning tree
    assert c["generating_set_sha256"] != a["generating_set_sha256"]
    assert a["generating_set_sha256"] == cert(0, TRI)["generating_set_sha256"]
    assert a["polar_distance"] == 0
    # two parallel edges: the same edge closes the cycle from either base, and the record still tells the bases apart
    two = [{"source": 0, "target": 1, "transport": ROT90_2}, {"source": 0, "target": 1, "transport": ROT90_2}]
    p0, p1 = (ok(kernel.judge("holonomy", dim=2, vertices=[0, 1], edges=two, base=b, bound=16)) for b in (0, 1))
    assert p0["generating_set_sha256"] != p1["generating_set_sha256"]


@pytest.mark.requirement("GM-TOP-119", "GM-TOP-118")
def test_t_hol_006_007(kernel: KernelProcess) -> None:
    ts = [[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]]
    v = ok(kernel.judge("graded_holonomy", dim=3, transports=ts))
    assert (v["record"], v["verdict"]) == ("Open", "Undetermined")
    for idx in ("LayerIndex", "HeadIndex", "CoordinateBlock"):
        refused(kernel.judge("graded_holonomy", dim=3, transports=ts, grading_authority=idx), "F-HOL-INDEX-SUBSTITUTED")
    refused(
        kernel.judge("graded_holonomy", dim=3, transports=ts, grading_authority="OrthogonalTransport"),
        "F-HOL-FILTRATION-EXTRACTED",
    )
    nil = [[0, 1, 0], [0, 0, 1], [0, 0, 0]]
    v = ok(kernel.judge("graded_holonomy", dim=3, transports=ts, grading_authority="CertifiedNilpotent", nilpotent=nil))
    assert v["record"] == "Graded"
    rot = [[[3, 5], [-4, 5], 0], [[4, 5], [3, 5], 0], [0, 0, 1]]
    refused(
        kernel.judge("graded_holonomy", dim=3, transports=[rot], grading_authority="CertifiedNilpotent", nilpotent=nil),
        "F-HOL-FILTRATION-EXTRACTED",
    )
