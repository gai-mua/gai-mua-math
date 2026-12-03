"""M2.6-5, the method calculus (E7, E9): the portfolio of routes and bootstrap across rounds.

E7: the routes of the Riemann hypothesis research line — Weil's positivity over the rationals, stalled on a missing
object of its paradigm (a positive form), and an auxiliary-function route of Stepanov's kind, stalled on a missing
ingredient (multiplicity) — are both kept alive: neither may be judged unfillable without no-go evidence, and each
keeps its floor.

E9: a result certified in round 1 is admitted, with the kernel's receipt, as a stand-in of round 2, where it fills the
gap that blocked the instance; a forged admission is refused when the kernel checks the certificate.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess
from gaimua.method import MethodClient
from gaimua.method.portfolio import INGREDIENT, OBJECT, Gap, Route, allocate, to_wire

pytestmark = pytest.mark.lean

FLOOR = Fraction(1, 5)
NOGO = {"kind": "literature", "reference": "a no-go result", "source": "[Ext:Weil1952]"}


def rh_routes() -> list[Route]:
    return [
        Route("positivity.binary-form", "number-field-Q", [Gap("positive-form", OBJECT)]),
        Route("aux-function.linear", "number-field-Q", [Gap("vanishing", INGREDIENT), Gap("size-bound", INGREDIENT)]),
    ]


def wire_route(r: Route) -> dict[str, Any]:
    return to_wire("p", [r], FLOOR)["routes"][0]


def refused(o: outcome.Outcome, code: str) -> None:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o


@pytest.mark.requirement("GM-MCL-016")
def test_no_route_dies_without_nogo(kernel: KernelProcess) -> None:
    weil, stepanov = rh_routes()
    for r in (weil, stepanov):
        refused(kernel.judge("method_route", route=wire_route(r), state="unfillable"), "F-MCL-NO-GO-ABSENT")
        o = kernel.judge("method_route", route=wire_route(r), state="unfilled")
        assert isinstance(o, outcome.Success), o
    refused(kernel.judge("method_route", route=wire_route(weil), state="filled"), "F-MCL-ROUTE-STATE-REFUSED")
    dead = Route(weil.skeleton, weil.world, weil.gaps, no_go=NOGO)
    o = kernel.judge("method_route", route=wire_route(dead), state="unfillable")
    assert isinstance(o, outcome.Success), o
    no_source = Route(weil.skeleton, weil.world, weil.gaps, no_go={**NOGO, "source": ""})
    refused(kernel.judge("method_route", route=wire_route(no_source), state="unfillable"), "F-MCL-NO-GO-ABSENT")


@pytest.mark.requirement("GM-MCL-016")
def test_gap_kind_required(kernel: KernelProcess) -> None:
    w = wire_route(rh_routes()[0])
    w["gaps"] = [{"role": "positive-form", "kind": ""}]
    refused(kernel.judge("method_route", route=w, state="unfilled"), "F-MCL-GAP-KIND-MISSING")


@pytest.mark.requirement("GM-MCL-017")
def test_portfolio_keeps_two_paradigms(kernel: KernelProcess) -> None:
    routes = allocate(rh_routes(), FLOOR)
    assert all(r.share >= FLOOR for r in routes)
    assert sum(r.share for r in routes) == 1
    # the missing ingredients are judged more constructible than the missing object, so the Stepanov route gets more
    assert routes[1].share > routes[0].share
    o = kernel.judge("method_portfolio", **to_wire("RH", routes, FLOOR))
    assert isinstance(o, outcome.Success), o
    assert set(o.value["skeletons_in_play"]) == {"positivity.binary-form", "aux-function.linear"}


@pytest.mark.requirement("GM-MCL-017")
def test_portfolio_refusals(kernel: KernelProcess) -> None:
    routes = allocate(rh_routes(), FLOOR)
    starved = [
        Route(r.skeleton, r.world, r.gaps, share=s)
        for r, s in zip(routes, [Fraction(1, 10), Fraction(9, 10)], strict=True)
    ]
    refused(kernel.judge("method_portfolio", **to_wire("RH", starved, FLOOR)), "F-MCL-PORTFOLIO-INADMISSIBLE")
    one = [routes[0], Route(routes[0].skeleton, "curve-over-F5", [], share=Fraction(1, 5))]
    refused(kernel.judge("method_portfolio", **to_wire("RH", one, FLOOR)), "F-MCL-PORTFOLIO-INADMISSIBLE")
    over = [Route(r.skeleton, r.world, r.gaps, share=Fraction(3, 5)) for r in routes]
    refused(kernel.judge("method_portfolio", **to_wire("RH", over, FLOOR)), "F-MCL-PORTFOLIO-INADMISSIBLE")


INST = "GaiMua.Method.Instances"
NEXT = "real-finite-sums-next"
ENTRY = {
    "world": NEXT,
    "skeleton": "positivity.binary-form",
    "role": "positive-form",
    "stand_in": "the form Σ (r fᵢ + s gᵢ)², certified in round 1",
    "kind": "proof",
    "certificate": f"{INST}.cs_form_nonneg ![1, 2, 3] ![4, 5, 7]",
    "profile": ["nonnegativity"],
    "source": "round 1",
}


@pytest.mark.requirement("GM-MCL-018", "GM-MCL-019")
def test_bootstrap_across_rounds(kernel: KernelProcess) -> None:
    m = MethodClient(kernel)
    before = m.check("positivity.binary-form", NEXT).result["outcome"]
    assert (before["code"], [g["role"] for g in before["gaps"]]) == ("F-MCL-ROLE-UNFILLED", ["positive-form"])
    # round 1: the kernel certifies the positive form of the second pair
    stmt = f"GaiMua.Method.Positivity.c0 ({INST}.csInst ![1, 2, 3] ![4, 5, 7])"
    r1 = kernel.call("check", {"statement": stmt, "proof": ENTRY["certificate"], "heartbeats": 400000}).outcome
    assert isinstance(r1, outcome.Success), r1
    receipt = r1.value["statement_sha256"]
    run = kernel.judge(
        "method_round",
        round=1,
        budget=10,
        attempts=[
            {"label": "positive form, pair 2", "cost": 3, "result": "certified", "receipt": receipt, "entry": ENTRY},
            {
                "label": "positive form over Q",
                "cost": 4,
                "result": "refused",
                "code": "F-MCL-ROLE-UNFILLED",
                "residual": "no positive form registered over Q (missing_paradigm_object)",
            },
        ],
    )
    assert isinstance(run, outcome.Success), run
    assert (run.value["budget"], run.value["spent"]) == (10, 7)
    (admitted,) = run.value["admitted"]
    assert admitted["role"] == "positive-form"
    assert run.value["residuals"] == ["no positive form registered over Q (missing_paradigm_object)"]
    # round 2: the admitted stand-in fills the gap; the kernel checks the whole instance
    after = m.kernel.call(
        "method.check",
        {
            "skeleton": "positivity.binary-form",
            "world": NEXT,
            "budget": 4,
            "admitted": [{"receipt": receipt, "entry": admitted}],
        },
    ).outcome
    assert isinstance(after, outcome.Success), after
    assert after.value["status"] == "E"


@pytest.mark.requirement("GM-MCL-018", "GM-MCL-019")
def test_round_refusals(kernel: KernelProcess) -> None:
    att = {"label": "a", "cost": 3, "result": "certified", "receipt": "r", "entry": ENTRY}
    refused(kernel.judge("method_round", round=1, budget=2, attempts=[att]), "F-MCL-ROUND-BUDGET-EXCEEDED")
    refused(
        kernel.judge("method_round", round=1, budget=9, attempts=[{**att, "receipt": ""}]), "F-MCL-ADMISSION-REFUSED"
    )
    bad_role = {**att, "entry": {**ENTRY, "role": "no-such-role"}}
    refused(kernel.judge("method_round", round=1, budget=9, attempts=[bad_role]), "F-MCL-ADMISSION-REFUSED")
    dropped = {"label": "b", "cost": 1, "result": "refused", "code": "F-X", "residual": ""}
    refused(kernel.judge("method_round", round=1, budget=9, attempts=[dropped]), "F-MCL-RESIDUAL-DROPPED")


@pytest.mark.requirement("GM-MCL-019")
def test_forged_admission_refused_at_use(kernel: KernelProcess) -> None:
    forged = {**ENTRY, "certificate": f"{INST}.cs_form_nonneg ![1, 2, 3] ![4, 5, 6]"}
    o = kernel.call(
        "method.check",
        {
            "skeleton": "positivity.binary-form",
            "world": NEXT,
            "budget": 4,
            "admitted": [{"receipt": "a receipt", "entry": forged}],
        },
    ).outcome
    assert isinstance(o, outcome.Rejection), o
    assert o.code == "F-MCL-CERTIFICATE-REFUSED"
    unreceipted = kernel.call(
        "method.check",
        {
            "skeleton": "positivity.binary-form",
            "world": NEXT,
            "budget": 4,
            "admitted": [{"receipt": "", "entry": ENTRY}],
        },
    ).outcome
    assert isinstance(unreceipted, outcome.Rejection), unreceipted
    assert unreceipted.code == "F-MCL-ROLE-UNFILLED"
