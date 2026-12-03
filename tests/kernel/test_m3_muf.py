"""M3-1, Chapter 41: MUF-H, bounded universal factorization (T-MUF-001 to T-MUF-006), and Problem 6.

Problem 6 (a verified encoding of limits over composition tables) is proved in ring R1 (`GaiMua.Universe.Limits`):
the encoding's solutions are the mediating morphisms, the uniqueness check is complete, and the certificate checker is
sound. The tests run the checker on four finite categories: the pullback square of §10.14 (a limit); the same square
with an apex X carrying two mediating arrows (uniqueness fails); with an apex Y carrying none (existence fails); and the
dual square, a pushout (a colimit, checked in the opposite category).
"""

from __future__ import annotations

from typing import Any

import pytest
from m2_fixtures import PULLBACK_SQUARE, category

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


# P = 0, A = 1, B = 2, C = 3; p = 4 : P -> A, q = 5 : P -> B, f = 6 : A -> C, g = 7 : B -> C, f p = g q = 8.
COSPAN = {"nodes": [1, 2, 3], "edges": [[0, 2, 6], [1, 2, 7]]}
CONE = {"apex": 0, "legs": [4, 5, 8]}
BASE_ARROWS = [(0, 0, 0), (1, 1, 1), (2, 2, 2), (3, 3, 3), (4, 0, 1), (5, 0, 2), (6, 1, 3), (7, 2, 3), (8, 0, 3)]
BASE_COMPS = [(6, 4, 8), (7, 5, 8)]
# X = 9 (identity 9) with two arrows u1 = 10, u2 = 11 : X -> P that both mediate to the cone (a = 12, b = 13, c = 14).
TWO = category(
    [0, 1, 2, 3, 9],
    [*BASE_ARROWS, (9, 9, 9), (10, 9, 0), (11, 9, 0), (12, 9, 1), (13, 9, 2), (14, 9, 3)],
    [
        *BASE_COMPS,
        (4, 10, 12),
        (4, 11, 12),
        (5, 10, 13),
        (5, 11, 13),
        (6, 12, 14),
        (7, 13, 14),
        (8, 10, 14),
        (8, 11, 14),
    ],
)
# Y = 9 with a cone d = 10, e = 11, h = 12 over the cospan and no arrow to P.
NONE_ = category(
    [0, 1, 2, 3, 9],
    [*BASE_ARROWS, (9, 9, 9), (10, 9, 1), (11, 9, 2), (12, 9, 3)],
    [*BASE_COMPS, (6, 10, 12), (7, 11, 12)],
)
# The dual: i = 4 : A -> Q, j = 5 : B -> Q, s = 6 : C -> A, t = 7 : C -> B, i s = j t = 8; the span A <- C -> B.
PUSHOUT = category(
    [0, 1, 2, 3],
    [(0, 0, 0), (1, 1, 1), (2, 2, 2), (3, 3, 3), (4, 1, 0), (5, 2, 0), (6, 3, 1), (7, 3, 2), (8, 3, 0)],
    [(4, 6, 8), (5, 7, 8)],
)
SPAN = {"nodes": [1, 2, 3], "edges": [[2, 0, 6], [2, 1, 7]]}


def subject(**kw: Any) -> dict[str, Any]:
    return {
        "kind": "finite-module",
        "base": "F_2",
        "size": 4,
        "normal_form": "smith",
        "verified_on_construction": ["relations-reduced"],
        **kw,
    }


REQUEST = {
    "subject": subject(),
    "coefficient_profile": "F_4",
    "competitor_class": "quotients-of-length<=2",
    "identity_strength": "Isomorphism",
    "resource_bound": 1000,
    "constraints": ["commutes"],
}


@pytest.mark.requirement("GM-MUE-022")
def test_t_muf_001(kernel: KernelProcess) -> None:
    ok(kernel.judge("muf_request", request=REQUEST))
    for field in ("subject", "coefficient_profile", "competitor_class", "identity_strength", "resource_bound"):
        r = refused(
            kernel.judge("muf_request", request={k: v for k, v in REQUEST.items() if k != field}), "F-MUF-UNPINNED"
        )
        assert r.field == field
    r = refused(
        kernel.judge("muf_request", request={**REQUEST, "subject": subject(kind="oracle")}), "F-MUF-SUBJECT-OFF-FLOOR"
    )
    assert r.field == "subject"


def result(**kw: Any) -> dict[str, Any]:
    return {
        "outcome": "Success",
        "method": "bounded-search",
        "scope": "quotients-of-length<=2",
        "witnesses": [{"competitor": f"q{i}", "witness": f"w{i}"} for i in range(4)],
        "class_covered": [4, 4],
        "non_promotion_ceiling": "R",
        "is_universal": False,
        **kw,
    }


@pytest.mark.requirement("GM-MUE-023")
def test_t_muf_002(kernel: KernelProcess) -> None:
    args = {"competitor_class": "quotients-of-length<=2", "class_size": 4}
    ok(kernel.judge("muf_result", **args, result=result()))  # run 1: class-relative
    refused(kernel.judge("muf_result", **args, result=result(is_universal=True)), "F-MUF-WITNESS-AS-UNIVERSAL")  # run 4
    refused(kernel.judge("muf_result", **args, result=result(scope="all competitors")), "F-MUF-CLASS-UNSCOPED")
    refused(
        kernel.judge("muf_result", **args, result=result(witnesses=result()["witnesses"][:1])),
        "F-MUF-WITNESS-AS-UNIVERSAL",
    )
    # on a finite category the search is class-relative with ceiling R; the universal property is established
    # separately, by the certificate checker of Problem 6
    v = ok(kernel.judge("muf_limit", category=PULLBACK_SQUARE, diagram=COSPAN, **CONE, bound=10))
    assert (v["outcome"], v["is_universal"], v["non_promotion_ceiling"]) == ("Success", False, "R")
    v = ok(kernel.judge("limit_certify", category=PULLBACK_SQUARE, diagram=COSPAN, **CONE))
    assert v["statement"] == "IsLimit"
    assert v["competitors"] == 1


@pytest.mark.requirement("GM-MUE-024")
def test_t_muf_003(kernel: KernelProcess) -> None:
    args = {"competitor_class": "quotients-of-length<=2", "class_size": 4}
    refused(
        kernel.judge("muf_result", **args, result={k: v for k, v in result().items() if k != "non_promotion_ceiling"}),
        "F-MUF-CEILING-ABSENT",
    )
    refused(kernel.judge("muf_result", **args, result=result(non_promotion_ceiling="E")), "F-MUF-CEILING-ABSENT")
    ok(kernel.judge("muf_derive", antecedents=["R", "R"], claimed="R"))
    refused(kernel.judge("muf_derive", antecedents=["R", "E"], claimed="E"), "F-MUF-CEILING-DROPPED")
    ok(kernel.judge("muf_derive", antecedents=["R"], claimed="Q"))


@pytest.mark.requirement("GM-MUE-025")
def test_t_muf_004(kernel: KernelProcess) -> None:
    args = {"competitor_class": "quotients-of-length<=2", "class_size": 4}
    ok(
        kernel.judge("muf_result", **args, result=result(outcome="Timeout", class_covered=[1, 4], witnesses=[]))
    )  # run 2
    refused(
        kernel.judge("muf_result", **args, result=result(outcome="Timeout", class_covered=None, witnesses=[])),
        "F-MUF-COVERAGE-UNREPORTED",
    )
    ok(
        kernel.judge(
            "muf_result",
            **args,
            result=result(outcome="Counterexample", obstruction="q1: no factorization", witnesses=[]),
        )
    )  # run 3
    refused(
        kernel.judge("muf_result", **args, result=result(outcome="Counterexample", witnesses=[])),
        "F-MUF-OUTCOME-MERGED",
    )
    refused(kernel.judge("muf_result", **args, result=result(outcome="Timeout/Unknown")), "F-MUF-OUTCOME-MERGED")
    # the bounded search on a finite category: a timeout with its coverage, then the counterexample with its competitor
    v = ok(kernel.judge("muf_limit", category=TWO, diagram=COSPAN, **CONE, bound=1))
    assert v["outcome"] == "Timeout"
    assert v["class_covered"] == [1, 2]
    v = ok(kernel.judge("muf_limit", category=TWO, diagram=COSPAN, **CONE, bound=2))
    assert v["outcome"] == "Counterexample"
    assert v["obstruction"] == {"apex": 9, "legs": [12, 13, 14]}


@pytest.mark.requirement("GM-MUE-023")
def test_problem6_checker(kernel: KernelProcess) -> None:
    # a limit: the solver's certificate is accepted; a forged certificate is refused at existence
    v = ok(kernel.judge("limit_certify", category=PULLBACK_SQUARE, diagram=COSPAN, **CONE))
    assert v["certificate"] == [{"apex": 0, "legs": [4, 5, 8], "witness": 0}]
    r = refused(
        kernel.judge(
            "limit_certify",
            category=PULLBACK_SQUARE,
            diagram=COSPAN,
            **CONE,
            certificate=[{"apex": 0, "legs": [4, 5, 8], "witness": 4}],
        ),
        "F-MUF-WITNESS-AS-UNIVERSAL",
    )
    assert r.field == "existence"
    r = refused(
        kernel.judge("limit_certify", category=PULLBACK_SQUARE, diagram=COSPAN, **CONE, certificate=[]),
        "F-MUF-WITNESS-AS-UNIVERSAL",
    )
    assert r.field == "existence"
    # uniqueness fails: X has two mediating arrows; the checker refuses even a valid witness, and refutes
    r = refused(kernel.judge("limit_certify", category=TWO, diagram=COSPAN, **CONE), "F-MUF-WITNESS-AS-UNIVERSAL")
    assert r.field == "uniqueness"
    v = ok(kernel.judge("limit_refute", category=TWO, diagram=COSPAN, **CONE))
    assert v["competitor"] == {"apex": 9, "legs": [12, 13, 14]}
    assert v["mediating"] == 2
    # existence fails: Y has none
    r = refused(kernel.judge("limit_certify", category=NONE_, diagram=COSPAN, **CONE), "F-MUF-WITNESS-AS-UNIVERSAL")
    assert r.field == "existence"
    v = ok(kernel.judge("limit_refute", category=NONE_, diagram=COSPAN, **CONE))
    assert v["mediating"] == 0
    # a refutation that refutes nothing, a non-cone, and an invalid category are refused
    refused(
        kernel.judge(
            "limit_refute", category=PULLBACK_SQUARE, diagram=COSPAN, **CONE, competitor={"apex": 0, "legs": [4, 5, 8]}
        ),
        "F-MUF-WITNESS-AS-UNIVERSAL",
    )
    refused(
        kernel.judge("limit_certify", category=PULLBACK_SQUARE, diagram=COSPAN, apex=3, legs=[6, 7, 3]),
        "F-MUF-WITNESS-AS-UNIVERSAL",
    )
    broken = {**PULLBACK_SQUARE, "composition": [c for c in PULLBACK_SQUARE["composition"] if c["result"] != 8]}
    refused(kernel.judge("limit_certify", category=broken, diagram=COSPAN, **CONE), "F-CAT-UNTYPED-GRAPH")
    # the colimit, through the opposite category: the pushout of the span is accepted, a wrong cocone is refused
    v = ok(kernel.judge("colimit_certify", category=PUSHOUT, diagram=SPAN, apex=0, legs=[4, 5, 8]))
    assert v["statement"] == "IsColimit"
    refused(
        kernel.judge("colimit_certify", category=PUSHOUT, diagram=SPAN, apex=3, legs=[6, 7, 3]),
        "F-MUF-WITNESS-AS-UNIVERSAL",
    )


FACADE = {
    "proxy": "proxy:A",
    "endomorphism": "End(A)",
    "equality": "exact-over-Q",
    "check": "exact",
    "matrix": [[1, 0], [0, 0]],
    "dim": 2,
    "inference": "bounded-statement",
}


@pytest.mark.requirement("GM-MUE-036")
def test_t_muf_005(kernel: KernelProcess) -> None:
    ok(kernel.judge("muf_facade", facade=FACADE))
    refused(kernel.judge("muf_facade", facade={**FACADE, "check": "numerical"}), "F-MUF-FACADE-OVERREACH")
    refused(kernel.judge("muf_facade", facade={**FACADE, "matrix": [[1, 0], [0, [1, 1000]]]}), "F-MUF-FACADE-OVERREACH")
    for inf in (
        "correspondence-split",
        "categorical-splitting",
        "geometric-image",
        "motive-membership",
        "no-projector",
    ):
        refused(kernel.judge("muf_facade", facade={**FACADE, "inference": inf}), "F-MUF-FACADE-OVERREACH")
    refused(kernel.judge("muf_facade", facade={**FACADE, "proxy": ""}), "F-MUF-FACADE-OVERREACH")


def attempt(i: str, disposition: str = "interruption", **kw: Any) -> dict[str, Any]:
    return {
        "attempt_id": i,
        "request": "req:1",
        "proxy_version": "proxy:A@1",
        "disposition": disposition,
        "witness_scope": "class:4",
        "claimed_scope": "class:4",
        "proposer": "MUF-H",
        "solver": "solver:z3",
        "certifier": "lean-kernel",
        **kw,
    }


@pytest.mark.requirement("GM-MUE-037")
def test_t_muf_006(kernel: KernelProcess) -> None:
    ledger = [attempt("a1")]
    refused(
        kernel.judge("muf_rewrite", **{"from": "interruption", "to": "bounded-nonexistence"}), "F-MUF-ATTEMPT-REWRITTEN"
    )
    refused(
        kernel.judge("muf_record", ledger=ledger, attempt=attempt("a2", certifier="solver:z3")),
        "F-MUF-ATTEMPT-REWRITTEN",
    )
    refused(
        kernel.judge("muf_record", ledger=ledger, attempt=attempt("a2", certifier="MUF-H")), "F-MUF-ATTEMPT-REWRITTEN"
    )
    refused(
        kernel.judge("muf_record", ledger=ledger, attempt=attempt("a2", "success", claimed_scope="all")),
        "F-MUF-ATTEMPT-REWRITTEN",
    )
    refused(
        kernel.judge("muf_record", ledger=ledger, attempt=attempt("a1", "bounded-nonexistence")),
        "F-MUF-ATTEMPT-REWRITTEN",
    )
    assert ok(kernel.judge("muf_record", ledger=ledger, attempt=attempt("a2", "success")))["attempts"] == 2
    v = ok(kernel.judge("muf_replay", ledger=ledger, attempt_id="a1", disposition="success"))
    assert v == {"diverged": True, "attempts": 1, "divergences": 1}
    v = ok(kernel.judge("muf_replay", ledger=ledger, attempt_id="a1", disposition="interruption"))
    assert v["diverged"] is False
