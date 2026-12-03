"""The Weyl world W10 (plan v13.1, campaign III): zero-weight multiplicities of monodromy representations.

Take a family of fourfolds whose geometric monodromy has connected Zariski closure `G`, acting irreducibly and
orthogonally on the vanishing part `V` of `H⁴`. As `q → ∞` the normalized Frobenius classes equidistribute in the
compact form of `G` (Deligne, Weil II; Katz–Sarnak). Outside a closed set of Haar measure 0, the Frobenius lies in a
maximal torus `T` and generates a Zariski-dense subgroup of it; the bound on the orders of roots of unity comes from
the degree of the Frobenius polynomial. For such a member:
* the root-of-unity eigenvalues of Frobenius are exactly those on the zero-weight space `V₀`, where `F = 1`;
* the Tate space of the vanishing part is `V₀`, and its dimension `m₀ = mult_V(0)` is the Tate multiplicity.

The laws of the ledger give:
* `m₀ = 0` — no algebraic class in `V`: nothing to prove;
* `m₀ = 1` — the rank-one law (T2-A-25): Hodge type for density-1 members;
* `m₀ ≥ 2` — the wall: the Tate space is a multiplicity space of dimension `m₀` with no further structure (ONF field
  `m = m₀`, `κ = none`).

`classify` computes `m₀` by Freudenthal's formula for every irreducible orthogonal representation in a range of
highest weights, for the simple types `A₁–A₄, B₂–B₄, C₂–C₄, D₄–D₅, G₂, F₄, E₆, E₇, E₈`. Orthogonality is self-duality
(`−w₀λ = λ`) with Frobenius–Schur indicator `(−1)^{⟨λ, 2ρ^∨⟩} = +1`. The Weyl dimension formula cross-checks the
multiplicities (the sum over the weight orbits must equal `dim V`).
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import product
from typing import Any

Vec = tuple[F, ...]


def _e(n: int, i: int, c: F = F(1)) -> list[F]:
    v = [F(0)] * n
    v[i] = c
    return v


def simple_roots(typ: str, r: int) -> list[Vec]:
    if typ == "A":
        return [tuple(F(int(k == i)) - F(int(k == i + 1)) for k in range(r + 1)) for i in range(r)]
    if typ in ("B", "C", "D"):
        out = [tuple(F(int(k == i)) - F(int(k == i + 1)) for k in range(r)) for i in range(r - 1)]
        if typ == "B":
            out.append(tuple(_e(r, r - 1)))
        elif typ == "C":
            out.append(tuple(_e(r, r - 1, F(2))))
        else:
            out.append(tuple(F(int(k in (r - 2, r - 1))) for k in range(r)))
        return out
    if typ == "G":
        return [(F(1), F(-1), F(0)), (F(-2), F(1), F(1))]
    if typ == "F":
        h = F(1, 2)
        return [(F(0), F(1), F(-1), F(0)), (F(0), F(0), F(1), F(-1)), (F(0), F(0), F(0), F(1)), (h, -h, -h, -h)]
    if typ == "E":
        h = F(1, 2)
        e8 = [
            (h, -h, -h, -h, -h, -h, -h, h),
            (F(1), F(1), *[F(0)] * 6),
            (F(-1), F(1), *[F(0)] * 6),
            (F(0), F(-1), F(1), *[F(0)] * 5),
            (F(0), F(0), F(-1), F(1), *[F(0)] * 4),
            (F(0), F(0), F(0), F(-1), F(1), F(0), F(0), F(0)),
            (*[F(0)] * 4, F(-1), F(1), F(0), F(0)),
            (*[F(0)] * 5, F(-1), F(1), F(0)),
        ]
        return e8[:r]
    raise ValueError(typ)


def ip(a: Vec, b: Vec) -> F:
    return sum((x * y for x, y in zip(a, b, strict=True)), F(0))


def add(a: Vec, b: Vec, c: F = F(1)) -> Vec:
    return tuple(x + c * y for x, y in zip(a, b, strict=True))


class RootSystem:
    def __init__(self, typ: str, r: int) -> None:
        self.typ, self.r = typ, r
        self.al = simple_roots(typ, r)
        self.co = [tuple(2 * x / ip(a, a) for x in a) for a in self.al]
        self.pos = self._positive_roots()
        n = len(self.al[0])
        C = [[ip(self.al[k], self.co[j]) for j in range(r)] for k in range(r)]
        Ci = _inv(C)
        self.om = [tuple(sum((Ci[i][k] * self.al[k][t] for k in range(r)), F(0)) for t in range(n)) for i in range(r)]
        self.rho = tuple(sum((w[t] for w in self.om), F(0)) for t in range(n))
        self.zero = tuple(F(0) for _ in range(n))

    def _positive_roots(self) -> list[Vec]:
        roots = set(self.al)
        frontier = list(self.al)
        while frontier:
            new = []
            for b in frontier:
                for a, ac in zip(self.al, self.co, strict=True):
                    # string: b + a is a root if ⟨b, a^∨⟩ < (length of the string below b)
                    p = 0
                    c = add(b, a, F(-1))
                    while c in roots:
                        p += 1
                        c = add(c, a, F(-1))
                    qn = p - ip(b, ac)
                    if qn > 0:
                        nb = add(b, a)
                        if nb not in roots:
                            roots.add(nb)
                            new.append(nb)
            frontier = new
        return sorted(roots)

    def pairing(self, lam: Vec, i: int) -> F:
        return ip(lam, self.co[i])

    def weight(self, m: tuple[int, ...]) -> Vec:
        out = self.zero
        for i, k in enumerate(m):
            out = add(out, self.om[i], F(k))
        return out

    def dominant(self, mu: Vec) -> Vec:
        changed = True
        while changed:
            changed = False
            for a, ac in zip(self.al, self.co, strict=True):
                c = ip(mu, ac)
                if c < 0:
                    mu = add(mu, a, -c)
                    changed = True
        return mu

    def is_dominant(self, mu: Vec) -> bool:
        return all(ip(mu, ac) >= 0 for ac in self.co)

    def in_cone(self, lam: Vec, mu: Vec) -> bool:
        """`λ − μ` is a non-negative integer combination of the simple roots."""
        d = add(lam, mu, F(-1))
        r = self.r
        A = [[ip(self.al[k], self.co[j]) for k in range(r)] for j in range(r)]
        b = [ip(d, self.co[j]) for j in range(r)]
        x = _solve(A, b)
        return all(c.denominator == 1 and c >= 0 for c in x)

    def dim(self, lam: Vec) -> F:
        out = F(1)
        lr = add(lam, self.rho)
        for a in self.pos:
            out *= ip(lr, a) / ip(self.rho, a)
        return out


def _inv(A: list[list[F]]) -> list[list[F]]:
    n = len(A)
    M = [list(r) + [F(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c], strict=True)]
    return [r[n:] for r in M]


def _solve(A: list[list[F]], b: list[F]) -> list[F]:
    Ai = _inv(A)
    return [sum((Ai[i][j] * b[j] for j in range(len(b))), F(0)) for i in range(len(b))]


def dominant_weights(R: RootSystem, lam: Vec) -> list[Vec]:
    seen = {lam}
    todo = [lam]
    while todo:
        mu = todo.pop()
        for a in R.pos:
            nu = add(mu, a, F(-1))
            if nu not in seen and R.is_dominant(nu) and R.in_cone(lam, nu):
                seen.add(nu)
                todo.append(nu)
    return sorted(seen, key=lambda v: -ip(add(lam, v, F(-1)), R.rho))


def multiplicities(R: RootSystem, lam: Vec) -> dict[Vec, int]:
    dom = dominant_weights(R, lam)
    dom.sort(key=lambda v: ip(add(lam, v, F(-1)), R.rho))  # by height of λ − μ
    mult: dict[Vec, int] = {lam: 1}
    lr2 = ip(add(lam, R.rho), add(lam, R.rho))

    def m(mu: Vec) -> int:
        d = R.dominant(mu)
        return mult.get(d, 0)

    for mu in dom:
        if mu == lam:
            continue
        s = F(0)
        for a in R.pos:
            k = 1
            while True:
                nu = add(mu, a, F(k))
                dn = R.dominant(nu)
                if dn not in mult and not R.in_cone(lam, dn):
                    break
                s += m(nu) * ip(nu, a)
                k += 1
                if k > 60:
                    break
        den = lr2 - ip(add(mu, R.rho), add(mu, R.rho))
        val = 2 * s / den
        assert val.denominator == 1, (mu, val)
        mult[mu] = int(val)
    return mult


def orbit_size(R: RootSystem, mu: Vec) -> int:
    orb = {mu}
    todo = [mu]
    while todo:
        x = todo.pop()
        for a, ac in zip(R.al, R.co, strict=True):
            y = add(x, a, -ip(x, ac))
            if y not in orb:
                orb.add(y)
                todo.append(y)
    return len(orb)


def orthogonal(R: RootSystem, lam: Vec) -> bool:
    neg = R.dominant(tuple(-x for x in lam))
    if neg != lam:
        return False
    h = sum((2 * ip(lam, a) / ip(a, a) for a in R.pos), F(0))
    return int(h) % 2 == 0


TYPES = [
    ("A", 1),
    ("A", 2),
    ("A", 3),
    ("A", 4),
    ("B", 2),
    ("B", 3),
    ("B", 4),
    ("C", 3),
    ("C", 4),
    ("D", 4),
    ("D", 5),
    ("G", 2),
    ("F", 4),
    ("E", 6),
    ("E", 7),
    ("E", 8),
]


def classify(max_coeff: int = 2, max_dim: int = 4000) -> dict[str, Any]:
    rows = []
    checks_ok = True
    for typ, r in TYPES:
        R = RootSystem(typ, r)
        for m in product(range(max_coeff + 1), repeat=r):
            if sum(m) == 0 or sum(m) > max_coeff:
                continue
            lam = R.weight(m)
            dim = R.dim(lam)
            if dim > max_dim or not orthogonal(R, lam):
                continue
            mult = multiplicities(R, lam)
            tot = sum(mult[mu] * orbit_size(R, mu) for mu in mult)
            ok = tot == dim
            checks_ok = checks_ok and ok
            m0 = mult.get(R.zero, 0)
            rows.append(
                {
                    "type": f"{typ}{r}",
                    "highest": m,
                    "dim": int(dim),
                    "m0": m0,
                    "dim_check": ok,
                    "law": "vacuous" if m0 == 0 else ("rank-one (T2-A-25)" if m0 == 1 else "wall: m = m0"),
                }
            )
    closed = [x for x in rows if x["m0"] <= 1]
    return {
        "rows": rows,
        "representations": len(rows),
        "closed": len(closed),
        "wall": len(rows) - len(closed),
        "dim_checks": checks_ok,
    }


def sanity() -> dict[str, Any]:
    """Known values: the adjoint representation has `m₀ = rank`; the standard representation of `SO(2r+1)` has
    `m₀ = 1`; that of `SO(2r)` has `m₀ = 0`; `E₈` has 240 roots."""
    out = {}
    R = RootSystem("B", 3)
    out["B3_std"] = multiplicities(R, R.weight((1, 0, 0))).get(R.zero, 0)
    R = RootSystem("D", 4)
    out["D4_std"] = multiplicities(R, R.weight((1, 0, 0, 0))).get(R.zero, 0)
    R = RootSystem("G", 2)
    out["G2_adj"] = multiplicities(R, R.weight((0, 1))).get(R.zero, 0)
    out["G2_7"] = multiplicities(R, R.weight((1, 0))).get(R.zero, 0)
    out["E8_roots"] = 2 * len(RootSystem("E", 8).pos)
    out["ok"] = out == {"B3_std": 1, "D4_std": 0, "G2_adj": 2, "G2_7": 1, "E8_roots": 240} | {"ok": out.get("ok")}
    out["ok"] = (out["B3_std"], out["D4_std"], out["G2_adj"], out["G2_7"], out["E8_roots"]) == (1, 0, 2, 1, 240)
    return out


__all__ = ["RootSystem", "TYPES", "classify", "multiplicities", "orthogonal", "sanity"]
