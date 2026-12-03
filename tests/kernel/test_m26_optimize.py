"""M2.6-3, the method calculus (E2, E3): parameter optimisation with certificates and the exponent ledger.

The ledgers below are those of `GaiMua.Core.Method.CostModels` (the chain of lifts, simplified model `S`; Dirichlet's
hyperbola method); the solver of ring R2 finds the certificates and ring R1 accepts them.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean


def q(x: Fraction | int) -> Any:
    f = Fraction(x)
    return f.numerator if f.denominator == 1 else [f.numerator, f.denominator]


def rat(j: Any) -> Fraction:
    return Fraction(j[0], j[1]) if isinstance(j, list) else Fraction(j)


def row(step: str, coeffs: list[Fraction | int], bound: Fraction | int, remedy: str = "none") -> dict[str, Any]:
    return {"step": step, "coeffs": [q(c) for c in coeffs], "bound": q(bound), "remedy": remedy}


PARAMS = [
    {"name": "θ", "form": "exponent", "source": "the chain length m = X^θ"},
    {"name": "E", "form": "exponent", "source": "the exponent of the bound"},
]
DOMAIN = [row("θ ≥ 0", [-1, 0], 0), row("θ ≤ 1", [1, 0], 1)]
DEFICIT = row("multiplicity not won by the chain", [-1, -1], -1, "lengthen the chain of lifts")
NAIVE = row(
    "cost of the lifts, counted naively",
    [Fraction(1, 2), -1],
    Fraction(-1, 2),
    "average over a family of Hecke characters (E6)",
)
AVERAGED = row("cost of the lifts, after averaging over Hecke characters", [1, -1], 0)
HALF = Fraction(1, 2)


def ledger(rows: list[dict[str, Any]], params: list[dict[str, Any]] = PARAMS) -> dict[str, Any]:
    return {"params": params, "rows": rows, "objective": [0, 1], "target": q(HALF)}


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


@pytest.mark.requirement("GM-MCL-012")
def test_two_thirds_is_a_located_barrier(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("method_ledger", ledger=ledger([DEFICIT, NAIVE, *DOMAIN])))
    assert v["verdict"] == "barrier"
    assert (rat(v["bound"]), rat(v["gap"])) == (Fraction(2, 3), Fraction(1, 6))
    assert v["steps"] == [DEFICIT["step"], NAIVE["step"]]
    assert "average over a family of Hecke characters (E6)" in v["remedies"]
    assert v["obstruction"]["position"] == v["steps"]


@pytest.mark.requirement("GM-MCL-010", "GM-MCL-011")
def test_square_root_balance(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("method_ledger", ledger=ledger([DEFICIT, AVERAGED, *DOMAIN])))
    assert v["verdict"] == "reached"
    assert [rat(x) for x in v["point"]] == [HALF, HALF]  # θ = 1/2: a chain of length √X
    assert rat(v["value"]) == HALF


@pytest.mark.requirement("GM-MCL-010")
def test_dirichlet_hyperbola(kernel: KernelProcess) -> None:
    rows = [
        row("the range a ≤ y contributes O(y)", [1, -1], 0),
        row("the complementary range contributes O(x/y)", [-1, -1], -1),
    ]
    v = ok(kernel.judge("method_ledger", ledger=ledger([*rows, *DOMAIN])))
    assert (v["verdict"], [rat(x) for x in v["point"]]) == ("reached", [HALF, HALF])


@pytest.mark.requirement("GM-MCL-010")
def test_forged_multipliers_refused(kernel: KernelProcess) -> None:
    o = kernel.judge(
        "method_ledger",
        ledger=ledger([DEFICIT, NAIVE, *DOMAIN]),
        point=[q(HALF), q(HALF)],
        multipliers=[q(HALF), q(HALF), 0, 0],
    )
    assert isinstance(o, outcome.Rejection), o
    assert o.code == "F-MCL-LP-CERTIFICATE-INVALID"
    # a claimed optimum below the certified bound is refused as well
    o = kernel.judge(
        "method_optimize",
        rows=[[-1, -1], [q(HALF), -1], [-1, 0], [1, 0]],
        bounds=[-1, q(-HALF), 0, 1],
        objective=[0, 1],
        point=[q(HALF), q(HALF)],
        multipliers=[q(Fraction(1, 3)), q(Fraction(2, 3)), 0, 0],
    )
    assert isinstance(o, outcome.Rejection), o


@pytest.mark.requirement("GM-MCL-011")
def test_malformed_ledger_refused(kernel: KernelProcess) -> None:
    bad = [{**PARAMS[0], "source": ""}, PARAMS[1]]
    o = kernel.judge("method_ledger", ledger=ledger([DEFICIT, AVERAGED, *DOMAIN], params=bad))
    assert isinstance(o, outcome.Rejection), o
    assert o.code == "F-MCL-LEDGER-ENTRY-MALFORMED"
    o = kernel.judge("method_ledger", ledger=ledger([{**DEFICIT, "step": ""}, AVERAGED, *DOMAIN]))
    assert isinstance(o, outcome.Rejection), o


@pytest.mark.requirement("GM-MCL-010")
def test_optimize_three_parameters(kernel: KernelProcess) -> None:
    # minimise x + y + z with x + y, y + z, x + z ≥ 1 and x, y, z ≥ 0: the optimum 3/2 at (1/2, 1/2, 1/2)
    rows = [[-1, -1, 0], [0, -1, -1], [-1, 0, -1], [-1, 0, 0], [0, -1, 0], [0, 0, -1]]
    v = ok(kernel.judge("method_optimize", rows=rows, bounds=[-1, -1, -1, 0, 0, 0], objective=[1, 1, 1]))
    assert rat(v["value"]) == Fraction(3, 2)
    assert [rat(x) for x in v["point"]] == [HALF, HALF, HALF]
    o = kernel.judge("method_optimize", rows=[[1], [-1]], bounds=[0, -1], objective=[1])  # x ≤ 0 and x ≥ 1
    assert isinstance(o, outcome.Unknown), o


@pytest.mark.requirement("GM-MCL-012")
def test_barrier_theorem_kernel_checked(kernel: KernelProcess) -> None:
    m = "GaiMua.Method.CostModels"
    stmt = (
        f"∀ x, GaiMua.Method.feasible {m}.chainNaive.A {m}.chainNaive.b {m}.chainNaive.objective x = true → "
        f"{m}.chainNaive.target < GaiMua.LinAlg.dot {m}.chainNaive.objective x"
    )
    r = kernel.call("check", {"statement": stmt, "proof": f"{m}.chainNaive_unreachable", "heartbeats": 400000})
    assert isinstance(r.outcome, outcome.Success), r.outcome
