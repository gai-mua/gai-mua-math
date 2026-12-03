"""M4-8: the mining of receipt regularities (`gaimua.discover.recurrence`) and the field filter of K3."""

from __future__ import annotations

from fractions import Fraction

import pytest

from gaimua.discover import recurrence as rc
from gaimua.discover.round3 import maybe_irreducible, poly_algebra


@pytest.mark.requirement("GM-TGD-009")
def test_fit_finds_the_shortest_recurrence() -> None:
    fib = [1, 1, 2, 3, 5, 8, 13, 21]
    assert rc.fit(fib) == [Fraction(1), Fraction(1)]
    assert rc.fit([3, 6, 12, 24, 48]) == [Fraction(2)]
    assert rc.fit([1, 2, 4]) is None  # too few terms to check what was fitted


@pytest.mark.requirement("GM-TGD-009")
def test_closed_form_from_a_family() -> None:
    # s_p(n) = ((p-1)/2)^2 a(n), a(1) = 2, a(2) = -1, a(n+1) = -a(n) + ((p-1)/4) a(n-1)
    def seq(p: int, n: int) -> list[int]:
        a, c = [2, -1], (p - 1) // 4
        while len(a) < n:
            a.append(-a[-1] + c * a[-2])
        return [((p - 1) // 2) ** 2 * x for x in a]

    fam = {p: ((p - 1) // 2, seq(p, 8)) for p in (5, 13, 17, 29)}
    cf, trace = rc.closed_form(fam, 1)
    assert cf is not None, trace
    assert cf.laws == ((Fraction(0), Fraction(-1)), (Fraction(1, 4), Fraction(-1, 4)))
    assert cf.value(37, 18, 6) == seq(37, 6)[5]
    bad = {**fam, 13: (6, [x + 1 for x in seq(13, 8)])}
    cf2, tr2 = rc.closed_form(bad, 1)
    assert cf2 is None
    assert "failed_at" in tr2


@pytest.mark.requirement("GM-TGD-006")
def test_field_filter_and_structure_constants() -> None:
    assert maybe_irreducible(3, [1, 0])  # x^2 + 1 over F_3
    assert not maybe_irreducible(3, [2, 0])  # x^2 + 2 = (x + 1)(x + 2)
    assert not maybe_irreducible(2, [1, 0, 1, 0])  # (x^2 + x + 1)^2
    alg = poly_algebra(3, [1, 0])
    assert alg["structure_constants"] == [[[1, 0], [0, 1]], [[0, 1], [2, 0]]]
