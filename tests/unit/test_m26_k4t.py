"""Campaign K4-T (M2.6-7): certified values of Weil's quadratic functional on the declared family.

The closed forms are checked against direct evaluation (the cross-correlation against its integral, translation
invariance of the functional), the normalisation against the zeros of zeta (the explicit formula, an independent
check), and the grid against its certificate (every value certified positive, the form positive definite).
"""

from __future__ import annotations

from fractions import Fraction

import pytest

flint = pytest.importorskip("flint")

from gaimua.campaigns import k4t  # noqa: E402

flint.ctx.prec = k4t.PREC


def direct_cross(X: int, f: tuple[int, int], g: tuple[int, int], u: Fraction) -> object:  # noqa: N803
    """`int f(v) g(v - u) dv` by Arb's rigorous integration."""
    ell = flint.arb(X).log()
    uu = flint.arb(u.numerator) / u.denominator * ell
    lo = max(flint.arb(f[0]) * ell, flint.arb(g[0]) * ell + uu)
    hi = min(flint.arb(f[1]) * ell, flint.arb(g[1]) * ell + uu)
    if not hi > lo:
        return flint.arb(0)
    return flint.acb.integral(lambda v, _: (v - uu / 2).exp(), lo, hi).real


@pytest.mark.requirement("GM-MCL-030")
@pytest.mark.parametrize(("f", "g"), [(k4t.PHI1, k4t.PHI1), (k4t.PHI1, k4t.PHI2), (k4t.PHI2, k4t.PHI1)])
def test_cross_correlation_closed_form(f: tuple[int, int], g: tuple[int, int]) -> None:
    X = 10  # noqa: N806
    pieces = k4t.cross(X, f, g)
    for u in (Fraction(-3, 2), Fraction(-1, 3), Fraction(0), Fraction(1, 4), Fraction(5, 4)):
        uu = flint.arb(u.numerator) / u.denominator * flint.arb(X).log()
        closed = flint.arb(0)
        for p in pieces:
            if p.s <= u <= p.t:
                closed = (flint.arb(p.alpha.numerator) / p.alpha.denominator) * (-uu / 2).exp() + (
                    flint.arb(p.beta.numerator) / p.beta.denominator
                ) * (uu / 2).exp()
                break
        assert abs(closed - direct_cross(X, f, g, u)) < flint.arb(10) ** -20, (f, g, u)


@pytest.mark.requirement("GM-MCL-030")
def test_translation_invariance() -> None:
    # phi2 is e^{-l/2} times the translate of e^{u/2} 1_{[-l, 0]}: its form is X^{-1} times that of the translate
    for X in (10, 100):  # noqa: N806
        a22 = k4t.psi(X, k4t.PHI2, k4t.PHI2)["psi"]
        base = k4t.psi(X, (-1, 0), (-1, 0))["psi"]
        assert abs(a22 - base / X) < flint.arb(10) ** -40


@pytest.mark.requirement("GM-MCL-030")
def test_normalisation_against_the_zeros() -> None:
    # the explicit formula: Psi(phi1 * phi1~) = sum_rho |phi1_hat(t_rho)|^2; beyond 1000 zeros the rest is the tail
    r = k4t.zeros_check(10, 1000)
    assert abs(r["relative_discrepancy"]) < 0.05, r


@pytest.mark.requirement("GM-MCL-030")
def test_grid_certified() -> None:
    rows = k4t.grid()
    assert [r["X"] for r in rows] == list(k4t.GRID_X)
    for r in rows:
        assert r["symmetric"]
        assert r["positive_definite"], r["X"]
        assert len(r["grid"]) == len(k4t.GRID_ETA)
        assert all(g["certified_positive"] for g in r["grid"]), r["X"]
