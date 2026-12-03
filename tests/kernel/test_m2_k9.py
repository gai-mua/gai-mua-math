"""Campaign K9 (Problem 20) and Chapter 36 through the Lean kernel and the axiom audit."""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean
PROJECT = Path(__file__).resolve().parents[2]
R = Fraction(4, 5)


def cov(rho: Fraction) -> list[list[list[int]]]:
    def q(x: Fraction) -> list[int]:
        return [x.numerator, x.denominator]

    m = [[Fraction(1) if j == k else Fraction(0) for k in range(4)] for j in range(4)]
    m[0][1] = m[1][0] = rho
    return [[q(x) for x in row] for row in m]


WEIGHTS = {"rloo": [[0, 1], [1, 3], [1, 3], [1, 3]], "chart_nerve": [[0, 1], [13, 15], [1, 15], [1, 15]]}
CHARTS = {"0": "c1", "1": "c1", "2": "c2", "3": "c3"}


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


def q(j: list[int]) -> Fraction:
    return Fraction(j[0], j[1])


@pytest.mark.requirement("GM-TOP-161")
def test_t_adv_001(kernel: KernelProcess) -> None:
    refused(kernel.judge("baseline_variance", covariance=cov(R), rollout=0, weights=WEIGHTS), "F-ADV-NERVE-ABSENT")
    ok(kernel.judge("baseline_variance", covariance=cov(R), rollout=0, weights=WEIGHTS, chart_assignment=CHARTS))


@pytest.mark.requirement("GM-TOP-162")
def test_t_adv_002(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("baseline_variance", covariance=cov(R), rollout=0, weights=WEIGHTS, chart_assignment=CHARTS))
    assert q(v["variances"]["rloo"]) == Fraction(4, 5)
    assert q(v["variances"]["chart_nerve"]) == Fraction(28, 75)
    assert v["uniform_condition_holds"] is False
    refused(
        kernel.judge(
            "baseline_variance",
            covariance=cov(R),
            rollout=0,
            weights=WEIGHTS,
            chart_assignment=CHARTS,
            claim_uniform_optimal=True,
        ),
        "F-ADV-UNIFORM-AS-OPTIMAL",
    )
    # uncorrelated: the condition holds and RLOO may be reported optimal (the K9 theorem rloo_optimal_uncorrelated)
    v = ok(
        kernel.judge(
            "baseline_variance",
            covariance=cov(Fraction(0)),
            rollout=0,
            weights=WEIGHTS,
            chart_assignment=CHARTS,
            claim_uniform_optimal=True,
        )
    )
    assert v["uniform_condition_holds"] is True
    assert q(v["variances"]["rloo"]) < q(v["variances"]["chart_nerve"])


@pytest.mark.requirement("GM-TOP-163")
def test_t_adv_003(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("effective_size", group_size=4, chart_size=2, rho=[4, 5], use_nominal=True), "F-ADV-NOMINAL-SIZE"
    )
    v = ok(kernel.judge("effective_size", group_size=4, chart_size=2, rho=[4, 5]))
    assert q(v["effective"]) == Fraction(20, 9) < 4


def test_k9_theorems_audited() -> None:
    audit = json.loads((PROJECT / "out" / "software" / "axiom-audit.json").read_text(encoding="utf-8"))
    thms = {t["name"]: t for t in audit["theorems"] if t["kind"] == "theorem"}
    for n in (
        "rloo_optimal_uncorrelated",
        "rloo_strictly_optimal",
        "grpo_eq_scaled_rloo",
        "chart_nerve_beats_rloo",
        "chart_nerve_strict",
        "chart_nerve_fixture",
    ):
        t = thms[f"GaiMua.NerveBaselines.{n}"]
        assert set(t["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}, n
    assert audit["findings"] == []
