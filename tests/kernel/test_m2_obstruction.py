"""Part IV Chapter 32 through the Lean kernel: the obstruction head, exactly over Q (the §32.12 triangle)."""

from __future__ import annotations

from fractions import Fraction
from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean

ONE = [[1]]


def edge(i: str, s: int, t: int, dim: int = 1, maps: tuple[Any, Any] = (ONE, ONE)) -> dict[str, Any]:
    fs, ft = maps
    return {
        "id": i,
        "source": s,
        "target": t,
        "dim": dim,
        "restriction_source": fs,
        "restriction_target": ft,
    }


TRIANGLE = {
    "vertices": [{"id": v, "dim": 1} for v in (0, 1, 2)],
    "edges": [edge("e01", 0, 1), edge("e12", 1, 2), edge("e20", 2, 0)],
}
FILLED = {**TRIANGLE, "triangles": [{"id": "t012", "edges": [["e01", 1], ["e12", 1], ["e20", 1]]}]}
ORIENT = {"e01": [0, 1], "e12": [1, 2], "e20": [2, 0]}


def datum(v: tuple[int, int, int], dim: int = 1, **extra: Any) -> dict[str, Any]:
    return {
        "values": {"e01": [v[0]], "e12": [v[1]], "e20": [v[2]]},
        "orientation": ORIENT,
        "stalk_type": "Q^1",
        "provenance": "Observed",
        "nerve_dimension": dim,
        "invariance": {"gauge": "g", "basepoint": "b", "refinement": "r"},
        "site_version": "s1",
        "cover_id": "c1",
        "link": "l1",
        **extra,
    }


def q(j: Any) -> Fraction:
    return Fraction(j[0], j[1]) if isinstance(j, list) else Fraction(j)


def head(kernel: KernelProcess, nerve: dict[str, Any], d: dict[str, Any], **kw: Any) -> dict[str, Any]:
    kw.setdefault("thresholds", [[1, 10], [1, 2]])
    kw.setdefault("left_threshold", 1)
    o = kernel.judge("obstruction_head", nerve=nerve, datum=d, **kw)
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


@pytest.mark.requirement("GM-TOP-073", "GM-TOP-077")
def test_s32_12_triangle(kernel: KernelProcess) -> None:
    rows = {(1, -1, 0): Fraction(0), (1, 0, 0): Fraction(1, 3), (1, 1, 1): Fraction(3), (0, 0, 0): Fraction(0)}
    for v, r2 in rows.items():
        c = head(kernel, TRIANGLE, datum(v))["certificate"]
        assert c["status"] == "CertifiedExactCocycle"
        assert q(c["right_residual"]["squared"]) == r2, v
        assert c["global_sections_dim"] == 1
        assert c["obstruction_space_dim"] == 1
    c = head(kernel, TRIANGLE, datum((1, 1, 1)))["certificate"]
    assert q(c["right_residual"]["normalised_squared"]) == 1
    assert c["conclusion"] == "the supplied edge datum is not the coboundary of any vertex assignment"
    assert "no global section" in c["does_not_establish"]
    assert isinstance(kernel.judge("record", shape="ObstructionCertificate", subject=c), outcome.Success)


@pytest.mark.requirement("GM-TOP-071")
def test_t_obs_005(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("obstruction_head", nerve=TRIANGLE, datum=datum((1, -1, 0), provenance="Derived")),
        "F-OBS-VERTEX-DERIVED",
    )
    c = head(kernel, TRIANGLE, datum((1, -1, 0)))["certificate"]
    assert q(c["right_residual"]["squared"]) == 0


@pytest.mark.requirement("GM-TOP-076")
def test_t_obs_010(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("obstruction_head", nerve=TRIANGLE, datum=datum((1, 0, 0), vertex_values=[0, 1, 1])),
        "F-OBS-VERTEX-DERIVED",
    )


@pytest.mark.requirement("GM-TOP-072")
def test_t_obs_006(kernel: KernelProcess) -> None:
    c = head(kernel, FILLED, datum((1, 1, 1), dim=2))["certificate"]
    assert q(c["curl_residual"]["squared"]) == 3
    assert q(c["right_residual"]["squared"]) == 0
    assert c["indexed_degree"] == 2
    c = head(kernel, FILLED, datum((1, -1, 0), dim=2))["certificate"]
    assert q(c["curl_residual"]["squared"]) == 0


@pytest.mark.requirement("GM-TOP-075")
def test_t_obs_009(kernel: KernelProcess) -> None:
    full = datum((1, 0, 0))
    for f in (
        "values",
        "orientation",
        "stalk_type",
        "provenance",
        "nerve_dimension",
        "invariance",
        "site_version",
        "cover_id",
        "link",
    ):
        v = head(kernel, TRIANGLE, {k: x for k, x in full.items() if k != f})
        assert v["certificate"]["status"] == "Undetermined", f
        assert "right_residual" not in v["certificate"], f
        assert v["decision"]["verdict"] == "NoClaim"


@pytest.mark.requirement("GM-TOP-067", "GM-TOP-068")
def test_t_obs_001_002(kernel: KernelProcess) -> None:
    c1 = head(kernel, TRIANGLE, datum((1, 0, 0)))["certificate"]
    c2 = head(kernel, FILLED, datum((1, 0, 0), dim=2))["certificate"]
    assert (c1["indexed_degree"], c2["indexed_degree"]) == (1, 2)
    assert c1["coherence_degree"] == 1
    assert c1["totalisation"] == "Partial"
    assert c1["truncation_hypothesis"] == "NotHeld"
    c3 = head(kernel, TRIANGLE, datum((1, 0, 0), truncation_hypothesis="Declared"))["certificate"]
    assert c3["totalisation"] == "Complete"
    v = head(kernel, FILLED, datum((1, 0, 0), dim=1))
    assert v["certificate"]["status"] == "Undetermined"


@pytest.mark.requirement("GM-TOP-070")
def test_t_obs_004(kernel: KernelProcess) -> None:
    star = {"vertices": [{"id": v, "dim": 1} for v in (0, 1, 2)], "edges": [edge("e01", 0, 1), edge("e02", 0, 2)]}
    d = {**datum((1, 0, 0)), "values": {"e01": [1], "e02": [0]}, "orientation": {"e01": [0, 1], "e02": [0, 2]}}
    c = head(kernel, star, d)["certificate"]
    assert c["capacity_regime"] == "CycleRank"
    assert c["obstruction_space_dim"] == 0
    wide = [[1], [1]]
    star2 = {**star, "edges": [edge("e01", 0, 1, 2, (wide, [[1], [2]])), edge("e02", 0, 2, 2, (wide, wide))]}
    d2 = {**d, "values": {"e01": [1, 0], "e02": [0, 0]}}
    c = head(kernel, star2, d2)["certificate"]
    assert c["capacity_regime"] == "HeterogeneousRank"
    assert c["obstruction_space_dim"] > 0


@pytest.mark.requirement("GM-TOP-083", "GM-TOP-084")
def test_t_obs_017_018(kernel: KernelProcess) -> None:
    c = head(kernel, TRIANGLE, datum((1, 0, 0)))["certificate"]
    for k in ("left_residual", "right_residual", "kernel_witness", "cokernel_witness"):
        assert c[k] is not None, k
    assert c["categorical_status"] == "Open"
    assert c["kernel_side"].startswith("structurally obstructed")


@pytest.mark.requirement("GM-TOP-086", "GM-TOP-087")
def test_t_obs_020_021(kernel: KernelProcess) -> None:
    a = head(kernel, TRIANGLE, datum((1, 0, 0)), left_threshold=100)["decision"]
    b = head(kernel, TRIANGLE, datum((1, 0, 0)), left_threshold=0)["decision"]
    assert a["verdict"] == b["verdict"]
    assert a["gated_on"] == "RightResidual"
    assert isinstance(kernel.judge("record", shape="AbstentionDecision", subject=a), outcome.Success)
    v = head(kernel, TRIANGLE, datum((1, 0, 0)), left_threshold=0)
    if q(v["certificate"]["left_residual"]["squared"]) > 0:
        assert v["decision"]["reconstruction_gate"] == "Suppressed"
        assert "reconstruction" not in v["decision"]
        assert v["certificate"]["blame"]
        assert v["certificate"]["cokernel_witness"]


@pytest.mark.requirement("GM-TOP-088")
def test_t_obs_022(kernel: KernelProcess) -> None:
    two_sided = {
        "vertices": [{"id": v, "dim": 1} for v in (0, 1, 2, 3)],
        "edges": [edge("e01", 0, 1), edge("e12", 1, 2), edge("e20", 2, 0), edge("e23", 2, 3)],
    }
    d = {
        **datum((1, 0, 0)),
        "values": {"e01": [1], "e12": [0], "e20": [0], "e23": [5]},
        "orientation": {**ORIENT, "e23": [2, 3]},
    }
    v = head(kernel, two_sided, d, thresholds=[[0, 1], [1, 1]])
    assert v["decision"]["verdict"] in ("ConflictReport", "Abstain")
    assert set(v["decision"]["conflicting_edges"]) <= {"e01", "e12", "e20"}
    assert v["decision"]["conflicting_edges"]
