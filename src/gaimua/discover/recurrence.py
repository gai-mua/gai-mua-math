"""C1 for receipt regularities: linear recurrences and closed forms mined from kernel counts (M4-PLAN §1.13 C1-C2).

A family of sequences — one per value of a parameter — is read from the kernel's counts. Mining is exact rational
linear algebra in ring R3; it proposes and decides nothing:

1. **factor** — the greatest common divisor of each sequence, and whether it is a square of a quantity the kernel
   reported (`normalize`);
2. **recurrence** — the shortest linear recurrence with constant coefficients that every term satisfies (`fit`, by
   solving the first `d` equations exactly and checking all the others);
3. **coefficients across the parameter** — an affine law for every coefficient in the parameter (`affine`);
4. **closed form** — the resulting statement, `s(n) = factor · u(n)` with `u` the recurrence and its initial terms
   (`closed_form`), written as a scoped conjecture with its falsifier: the kernel's counts on parameters and indices
   outside the mined range.

A recurrence that fits fewer than `2d + 2` terms is not proposed: it would fit by construction.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import gcd, isqrt


def solve(rows: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction] | None:
    """The unique solution of a square linear system over Q, or None when it is singular."""
    n = len(rows)
    m = [[*r, b] for r, b in zip(rows, rhs, strict=True)]
    for c in range(n):
        piv = next((r for r in range(c, n) if m[r][c] != 0), None)
        if piv is None:
            return None
        m[c], m[piv] = m[piv], m[c]
        inv = 1 / m[c][c]
        m[c] = [x * inv for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c], strict=True)]
    return [m[r][n] for r in range(n)]


def fit(seq: list[int], max_order: int = 3) -> list[Fraction] | None:
    """Coefficients `c` of the shortest recurrence `s(n+d) = c_1 s(n+d-1) + … + c_d s(n)` satisfied by every term.

    A recurrence is proposed only when at least `2d + 2` terms are available, so that two terms check what the first
    `2d` fixed.
    """
    s = [Fraction(x) for x in seq]
    for d in range(1, max_order + 1):
        if len(s) < 2 * d + 2:
            return None
        rows = [[s[i + d - 1 - j] for j in range(d)] for i in range(d)]
        sol = solve(rows, [s[i + d] for i in range(d)])
        if sol is None:
            continue
        if all(s[i + d] == sum(sol[j] * s[i + d - 1 - j] for j in range(d)) for i in range(len(s) - d)):
            return sol
    return None


def affine(xs: list[int], ys: list[Fraction]) -> tuple[Fraction, Fraction] | None:
    """`(a, b)` with `y = a x + b` at every point, from the first two points and checked on all."""
    if len(xs) < 3 or xs[0] == xs[1]:
        return None
    a = (ys[1] - ys[0]) / (xs[1] - xs[0])
    b = ys[0] - a * xs[0]
    return (a, b) if all(y == a * x + b for x, y in zip(xs, ys, strict=True)) else None


def normalize(seq: list[int], size: int) -> tuple[int, list[int]] | None:
    """The common factor of a sequence when it is `size²` exactly, and the quotient sequence; else None."""
    g = 0
    for x in seq:
        g = gcd(g, abs(x))
    if g == 0 or isqrt(g) ** 2 != g or isqrt(g) != size:
        return None
    return g, [x // g for x in seq]


@dataclass(frozen=True, slots=True)
class ClosedForm:
    """`s_p(n) = size_p² · u_p(n)`, `u_p(n+d) = Σ_j (a_j p + b_j) u_p(n+d-j)`, initial terms `init` from `n0`."""

    n0: int
    init: tuple[Fraction, ...]
    laws: tuple[tuple[Fraction, Fraction], ...]

    def coefficients(self, p: int) -> list[Fraction]:
        """The recurrence coefficients at parameter `p`."""
        return [a * p + b for a, b in self.laws]

    def value(self, p: int, size: int, n: int) -> Fraction:
        """The predicted term `s_p(n)`."""
        u = list(self.init)
        cs = self.coefficients(p)
        d = len(cs)
        while len(u) <= n - self.n0:
            u.append(sum((cs[j] * u[-1 - j] for j in range(d)), Fraction(0)))
        return Fraction(size) ** 2 * u[n - self.n0]

    def statement(self) -> str:
        """The conjecture in words."""
        terms = " + ".join(f"({a} p + {b}) u(n-{j + 1})" for j, (a, b) in enumerate(self.laws))
        start = ", ".join(f"u({self.n0 + i}) = {v}" for i, v in enumerate(self.init))
        return f"s_p(n) = |A_p|^2 u(n), u(n) = {terms}, {start}"


def closed_form(family: dict[int, tuple[int, list[int]]], n0: int) -> tuple[ClosedForm | None, dict[str, object]]:
    """Mine a family `p -> (size_p, [s_p(n0), s_p(n0+1), …])` for a closed form; the trace of every step."""
    trace: dict[str, object] = {"normalized": {}, "recurrences": {}}
    norm: dict[int, list[int]] = {}
    for p, (size, seq) in sorted(family.items()):
        nz = normalize(seq, size)
        if nz is None:
            trace["failed_at"] = f"normalize p = {p}"
            return None, trace
        norm[p] = nz[1]
        trace["normalized"] = {**trace["normalized"], p: nz[1]}  # type: ignore[dict-item]
    recs: dict[int, list[Fraction]] = {}
    for p, u in norm.items():
        c = fit(u)
        if c is None:
            trace["failed_at"] = f"recurrence p = {p}"
            return None, trace
        recs[p] = c
    trace["recurrences"] = {p: [str(x) for x in c] for p, c in recs.items()}
    orders = {len(c) for c in recs.values()}
    if len(orders) != 1:
        trace["failed_at"] = "orders differ across the parameter"
        return None, trace
    d = orders.pop()
    ps = sorted(recs)
    laws: list[tuple[Fraction, Fraction]] = []
    for j in range(d):
        law = affine(ps, [recs[p][j] for p in ps])
        if law is None:
            trace["failed_at"] = f"no affine law for coefficient {j + 1}"
            return None, trace
        laws.append(law)
    inits = {tuple(norm[p][:d]) for p in ps}
    if len(inits) != 1:
        trace["failed_at"] = "initial terms depend on the parameter"
        return None, trace
    cf = ClosedForm(n0, tuple(Fraction(x) for x in inits.pop()), tuple(laws))
    trace["laws"] = [[str(a), str(b)] for a, b in laws]
    return cf, trace
