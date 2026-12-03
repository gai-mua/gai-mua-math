"""The intersection-theory kernel of the engine (M5, S5 optimized plan, upgrade E2) and the structure miner (E3).

Exact Chow-ring computations on products of projective spaces `P^{n_1} × … × P^{n_k}` and on complete intersections
of multidegree divisors in them:

* `chi_top` — topological Euler characteristic `∫ c_top(T_X)`;
* `integral` — `∫_X H^e` for a monomial;
* `disc_degree` — the degree of the discriminant of `|L|` on a smooth `M`: `Σ_i (i + 1)(−1)^{n−i} c_{n−i}(T_M) L^i`;
* `h0_line` — `h⁰` of `O(a_1, …, a_k)` on the product (`Π C(n_i + a_i, n_i)` for `a_i ≥ 0`), used for `h^{n,0}` of
  hypersurfaces through adjunction and the Koszul resolution (`hn0_hypersurface`).

The structure miner (`structures`) lists, for a hypersurface `X` of multidegree `D` in a product, the fibrations
given by the projections:
* the fibre type over each factor;
* uniruledness of the general fibre, read from the adjunction degree on the fibre;
* the Betti gate for fibrations over `P¹`: `χ(X) = 2χ(Y) + N` with `N` the discriminant degree, an independent
  count;
* quadric-bundle structures (degree 2 in one factor `P³` over a surface).

All values are exact integers. They are proposals for the kernel, whose `decide` re-checks every number used in a
Lean chain.
"""

from __future__ import annotations

from itertools import product as iprod
from math import comb, prod
from typing import Any

Mono = tuple[int, ...]
Poly = dict[Mono, int]


def _mul(p: Poly, q: Poly, dims: tuple[int, ...]) -> Poly:
    out: Poly = {}
    for e, x in p.items():
        for f, y in q.items():
            g = tuple(a + b for a, b in zip(e, f, strict=True))
            if all(gi <= n for gi, n in zip(g, dims, strict=True)):
                out[g] = out.get(g, 0) + x * y
    return {k: v for k, v in out.items() if v}


def _lin(D: tuple[int, ...]) -> Poly:
    k = len(D)
    return {tuple(1 if j == i else 0 for j in range(k)): D[i] for i in range(k) if D[i]}


def _one(k: int) -> Poly:
    return {tuple([0] * k): 1}


def _inv1(lin: Poly, dims: tuple[int, ...]) -> Poly:
    out, term = _one(len(dims)), _one(len(dims))
    neg = {kk: -v for kk, v in lin.items()}
    for _ in range(sum(dims) + 1):
        term = _mul(term, neg, dims)
        for kk, v in term.items():
            out[kk] = out.get(kk, 0) + v
    return {kk: v for kk, v in out.items() if v}


def chern_ambient(dims: tuple[int, ...]) -> Poly:
    c = _one(len(dims))
    for i, n in enumerate(dims):
        f: Poly = {}
        for j in range(n + 1):
            f[tuple(j if t == i else 0 for t in range(len(dims)))] = comb(n + 1, j)
        c = _mul(c, f, dims)
    return c


def chern_ci(dims: tuple[int, ...], divs: list[tuple[int, ...]]) -> Poly:
    c = chern_ambient(dims)
    for D in divs:
        c = _mul(c, _inv1(_lin(D), dims), dims)
    return c


def _deg(e: Mono) -> int:
    return sum(e)


def integral(dims: tuple[int, ...], divs: list[tuple[int, ...]], cls: Poly) -> int:
    """`∫_X cls` for the complete intersection `X` of the divisors in the product."""
    tot = dict(cls)
    for D in divs:
        tot = _mul(tot, _lin(D), dims)
    return tot.get(dims, 0)


def chi_top(dims: tuple[int, ...], divs: list[tuple[int, ...]]) -> int:
    n = sum(dims) - len(divs)
    c = chern_ci(dims, divs)
    top = {k: v for k, v in c.items() if _deg(k) == n}
    return integral(dims, divs, top)


def disc_degree(dims: tuple[int, ...], divs: list[tuple[int, ...]], L: tuple[int, ...]) -> int:
    """Degree of the discriminant of `|L|` restricted to the smooth complete intersection `M` (dimension `n`)."""
    n = sum(dims) - len(divs)
    c = chern_ci(dims, divs)
    tot = 0
    Lp = _one(len(dims))
    for i in range(n + 1):
        cn = {k: v for k, v in c.items() if _deg(k) == n - i}
        tot += (i + 1) * (-1) ** (n - i) * integral(dims, divs, _mul(cn, Lp, dims))
        Lp = _mul(Lp, _lin(L), dims)
    return tot


def h0_line(dims: tuple[int, ...], a: tuple[int, ...]) -> int:
    if any(x < 0 for x in a):
        return 0
    return prod(comb(n + x, n) for n, x in zip(dims, a, strict=True))


def hn0_hypersurface(dims: tuple[int, ...], D: tuple[int, ...]) -> int:
    """`h^{n,0}` of a smooth hypersurface of multidegree `D`: `h⁰(K_X) = h⁰(O(D − (n_i + 1)))` minus `h⁰` of `O(−(n_i+1))`
    (zero), by adjunction and `0 → K_amb → K_amb(D) → K_X → 0` with `H¹(K_amb) = 0` (product of projective spaces,
    dimension ≥ 2)."""
    return h0_line(dims, tuple(d - n - 1 for d, n in zip(D, dims, strict=True)))


def betti_hypersurface(dims: tuple[int, ...], D: tuple[int, ...]) -> dict[str, int]:
    """Betti numbers of a smooth ample hypersurface by Lefschetz: below the middle as the ambient, the middle from
    `χ_top`."""
    n = sum(dims) - 1
    amb = [0] * (2 * sum(dims) + 1)
    for e in iprod(*[range(m + 1) for m in dims]):
        amb[2 * sum(e)] += 1
    b = [0] * (2 * n + 1)
    for i in range(n):
        b[i] = amb[i]
        b[2 * n - i] = amb[i]
    chi = chi_top(dims, [D])
    rest = sum((-1) ** i * b[i] for i in range(2 * n + 1) if i != n)
    b[n] = (chi - rest) * (-1) ** n
    return {f"b{i}": b[i] for i in range(2 * n + 1)} | {"chi": chi}


def fibration_gate(fdims: tuple[int, ...], D: tuple[int, ...], a: int) -> dict[str, Any]:
    """`X ⊂ P¹ × M` of multidegree `(a, D)`, `M = Π P^{n_i}` of dimension 4, fibred over `P¹` in `Y ∈ |O(D)|` (a
    threefold). Gate: `χ(X) = 2χ(Y) + N` with `N = a · disc_degree(M, O(D))`, and the Leray count
    `b₄(X) = 2 b₂(Y) + N − 2 b₃(Y)` against `b₄` from Lefschetz and `χ_top`."""
    dims = (1, *fdims)
    bX = betti_hypersurface(dims, (a, *D))
    bY = betti_hypersurface(fdims, D)
    N = a * disc_degree(fdims, [], D)
    leray = 2 * bY["b2"] + N - 2 * bY["b3"]
    return {
        "X": {"dims": dims, "deg": (a, *D)},
        "chi_X": bX["chi"],
        "chi_Y": bY["chi"],
        "N": N,
        "b2_Y": bY["b2"],
        "b3_Y": bY["b3"],
        "b4_X": bX["b4"],
        "b4_leray": leray,
        "gate": bX["chi"] == 2 * bY["chi"] + N and bX["b4"] == leray,
        "fibre_uniruled": all(d <= n for d, n in zip(D, fdims, strict=True)),
        "h40_X": hn0_hypersurface(dims, (a, *D)),
        "h30_Y": hn0_hypersurface(fdims, D),
    }


def quadric_bundle_gate(d: int) -> dict[str, Any]:
    """`X ⊂ P² × P³` of bidegree `(d, 2)`: a quadric surface bundle over `P²` with discriminant curve of degree `4d`.
    Gate: `b₄(X) = 3 + (b₂(S̃) − 1)` with `S̃` the double cover branched along the discriminant
    (`χ(S̃) = 6 + 4d(4d − 3)`, `b₁ = 0`), against `b₄` from Lefschetz and `χ_top`."""
    bX = betti_hypersurface((2, 3), (d, 2))
    chiS = 6 + 4 * d * (4 * d - 3)
    b2S = chiS - 2
    pg = h0_line((2,), (2 * d - 3,))
    return {
        "d": d,
        "b4_X": bX["b4"],
        "b3_X": bX["b3"],
        "b2_St": b2S,
        "pg_St": pg,
        "predicted_b4": 3 + b2S - 1,
        "gate": bX["b4"] == 3 + b2S - 1 and bX["b3"] == 0,
        "trivial_gram": [[integral((2, 3), [(d, 2)], {e: 1}) for e in row] for row in (((2, 0) and [(4, 0)],))]
        if False
        else _tq(d),
        "h40_X": hn0_hypersurface((2, 3), (d, 2)),
        "h31_X": pg,
    }


def _tq(d: int) -> list[list[int]]:
    """Gram of `{H₁², H₁H₂, H₂²}` on the `(d, 2)` hypersurface."""
    basis = [(2, 0), (1, 1), (0, 2)]
    return [[integral((2, 3), [(d, 2)], {(e[0] + f[0], e[1] + f[1]): 1}) for f in basis] for e in basis]


def structures(families: list[tuple[tuple[int, ...], tuple[int, ...]]]) -> list[dict[str, Any]]:
    """The structure miner (E3) on hypersurfaces in products: each projection to a factor and its fibre type."""
    out = []
    for dims, D in families:
        n = sum(dims) - 1
        rec: dict[str, Any] = {
            "dims": dims,
            "deg": D,
            "dim": n,
            "h40": hn0_hypersurface(dims, D) if n == 4 else None,
            "fibrations": [],
        }
        for i, m in enumerate(dims):
            fd = tuple(x for j, x in enumerate(dims) if j != i)
            fD = tuple(x for j, x in enumerate(D) if j != i)
            fib_dim = n - m
            kind = "fibration" if fib_dim > 0 else "finite"
            uniruled = all(dd <= nn for dd, nn in zip(fD, fd, strict=True)) and sum(fD) > 0
            quad = len(fd) == 1 and fD == (2,) and fd[0] - 1 == 2
            rec["fibrations"].append(
                {
                    "base": f"P{m}",
                    "fibre_dim": fib_dim,
                    "kind": kind,
                    "fibre_uniruled_adjunction": uniruled,
                    "quadric_surface_bundle": quad,
                }
            )
        out.append(rec)
    return out


__all__ = [
    "betti_hypersurface",
    "chi_top",
    "disc_degree",
    "fibration_gate",
    "h0_line",
    "hn0_hypersurface",
    "integral",
    "quadric_bundle_gate",
    "structures",
]


# ------------------------------------------------------------------ χ_y genus and Hodge numbers (plan v7, E10)

from fractions import Fraction as _F  # noqa: E402


def _ser_mul(p: dict[Mono, _F], q: dict[Mono, _F], dims: tuple[int, ...]) -> dict[Mono, _F]:
    out: dict[Mono, _F] = {}
    for e, x in p.items():
        for f, y in q.items():
            g = tuple(a + b for a, b in zip(e, f, strict=True))
            if all(gi <= n for gi, n in zip(g, dims, strict=True)):
                out[g] = out.get(g, _F(0)) + x * y
    return {k: v for k, v in out.items() if v}


def _exp_lin(c: list[int], s: int, dims: tuple[int, ...]) -> dict[Mono, _F]:
    """`exp(s · Σ c_i h_i)` truncated."""
    lin = {tuple(1 if j == i else 0 for j in range(len(dims))): _F(s * c[i]) for i in range(len(dims)) if c[i]}
    out = {tuple([0] * len(dims)): _F(1)}
    term = dict(out)
    for k in range(1, sum(dims) + 1):
        term = _ser_mul(term, lin, dims)
        term = {kk: v / k for kk, v in term.items()}
        for kk, v in term.items():
            out[kk] = out.get(kk, _F(0)) + v
    return {k: v for k, v in out.items() if v}


def _todd_factor(c: list[int], dims: tuple[int, ...]) -> dict[Mono, _F]:
    """`x / (1 − e^{−x})` for `x = Σ c_i h_i`, truncated (Bernoulli series)."""
    from math import factorial  # noqa: PLC0415

    B = [_F(1), _F(1, 2), _F(1, 6), _F(0), _F(-1, 30), _F(0), _F(1, 42), _F(0), _F(-1, 30), _F(0), _F(5, 66)]
    lin = {tuple(1 if j == i else 0 for j in range(len(dims))): _F(c[i]) for i in range(len(dims)) if c[i]}
    out = {tuple([0] * len(dims)): _F(1)}
    pw = dict(out)
    for k in range(1, sum(dims) + 1):
        pw = _ser_mul(pw, lin, dims)
        coef = B[k] / factorial(k) if k < len(B) else _F(0)
        for kk, v in pw.items():
            out[kk] = out.get(kk, _F(0)) + coef * v
    return {k: v for k, v in out.items() if v}


def _ser_inv(p: dict[Mono, _F], dims: tuple[int, ...]) -> dict[Mono, _F]:
    z = tuple([0] * len(dims))
    a0 = p[z]
    rest = {k: -v / a0 for k, v in p.items() if k != z}
    out = {z: _F(1)}
    term = {z: _F(1)}
    for _ in range(sum(dims) + 1):
        term = _ser_mul(term, rest, dims)
        for kk, v in term.items():
            out[kk] = out.get(kk, _F(0)) + v
    return {k: v / a0 for k, v in out.items() if v}


def chi_omega(dims: tuple[int, ...], D: tuple[int, ...]) -> list[int]:
    """`χ(Ω^p_X)`, `p = 0 … dim X`, for a smooth hypersurface of multidegree `D` in `Π P^{n_i}` (Hirzebruch–Riemann–Roch:
    `χ_y = ∫_X Π_roots (1 + y e^{−x}) x / (1 − e^{−x})`, the tangent roots of the ambient (Euler sequences) minus the
    normal root `D`)."""
    n = sum(dims) - 1
    k = len(dims)
    res = []
    # χ_y as a polynomial in y: compute for y = 0..n and interpolate (exact)
    vals = []
    for y in range(n + 1):
        tot = {tuple([0] * k): _F(1)}
        for i, ni in enumerate(dims):
            c = [1 if j == i else 0 for j in range(k)]
            fac = _ser_mul(
                _todd_factor(c, dims),
                {kk: (v * y if kk != tuple([0] * k) else v + 0) for kk, v in {tuple([0] * k): _F(1)}.items()},
                dims,
            )
            one_plus = {tuple([0] * k): _F(1)}
            ey = _exp_lin(c, -1, dims)
            one_plus = {kk: one_plus.get(kk, _F(0)) + y * ey.get(kk, _F(0)) for kk in set(one_plus) | set(ey)}
            f = _ser_mul(_todd_factor(c, dims), one_plus, dims)
            for _ in range(ni + 1):
                tot = _ser_mul(tot, f, dims)
            # the Euler sequence: T ⊕ O = O(1)^{n+1}; the O contributes (1 + y) · 1, divide
            tot = {kk: v / (1 + y) for kk, v in tot.items()}
            _ = fac
        cD = list(D)
        oneD = {tuple([0] * k): _F(1)}
        eD = _exp_lin(cD, -1, dims)
        oneD = {kk: oneD.get(kk, _F(0)) + y * eD.get(kk, _F(0)) for kk in set(oneD) | set(eD)}
        nf = _ser_mul(_todd_factor(cD, dims), oneD, dims)
        tot = _ser_mul(tot, _ser_inv(nf, dims), dims)
        # ∫_X = ∫_P [D] ·
        top = _ser_mul(tot, {tuple(1 if j == i else 0 for j in range(k)): _F(D[i]) for i in range(k) if D[i]}, dims)
        vals.append(top.get(dims, _F(0)))
    # interpolate χ_y(y) = Σ_p χ(Ω^p) (−1)^p? HRR: χ_y = Σ_p χ(Ω^p) y^p
    from itertools import combinations  # noqa: PLC0415

    m = n + 1
    A = [[_F(y) ** p for p in range(m)] for y in range(m)]
    b = list(vals)
    for col in range(m):
        piv = next(r for r in range(col, m) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        b[col], b[piv] = b[piv], b[col]
        for r in range(m):
            if r != col and A[r][col] != 0:
                fct = A[r][col] / A[col][col]
                A[r] = [x - fct * yv for x, yv in zip(A[r], A[col], strict=True)]
                b[r] -= fct * b[col]
    res = [b[p] / A[p][p] for p in range(m)]
    _ = combinations
    assert all(x.denominator == 1 for x in res), res
    return [int(x) for x in res]


def hodge4(dims: tuple[int, ...], D: tuple[int, ...]) -> dict[str, int]:
    """`h^{4,0}`, `h^{3,1}`, `h^{2,2}` of a smooth ample hypersurface fourfold in a product (Lefschetz below the middle:
    `h^{p,q} = 0` for `p ≠ q`, `p + q < 4`, and `h^{p,p}` from the ambient)."""
    chi = chi_omega(dims, D)
    amb = [0] * 6
    for e in iprod(*[range(m + 1) for m in dims]):
        if sum(e) <= 5:
            amb[sum(e)] += 1
    # χ(Ω⁰) = 1 + h^{0,4}; χ(Ω¹) = −h^{1,1} − h^{1,3}; χ(Ω²) = h^{2,2} (+ h^{2,0}, h^{2,4} = 0 below/above by Lefschetz… )
    h40 = chi[0] - 1
    h11 = amb[1]
    h31 = -chi[1] - h11
    h22 = chi[2]
    return {"h40": h40, "h31": h31, "h22": h22, "chi": chi}  # pyright: ignore[reportReturnType]
