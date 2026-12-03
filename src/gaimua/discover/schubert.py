"""Schubert calculus on G(2, n+1) for Fano schemes of lines on hypersurfaces (D60, P4.6, item 1).

`F = F(Y) ⊂ G(2, n + 1)` is the zero locus of a section of `Sym^d S*` (rank `d + 1`). With Chern roots `x₁, x₂` of `S*`,
`∫_G f = (−1)^{1}/2 · [x₁^{n} x₂^{n}] f · (x₁ − x₂)²` (checked: `∫ σ₁^8 = 14` on `G(2, 6)`). The engine computes the
Chern numbers of `F` and `χ(O_F)`; for a surface `χ = (c₁² + c₂)/12`, for a threefold `χ = c₁c₂/24`.
"""

from __future__ import annotations

from fractions import Fraction as Fr
from typing import Any

Poly = dict[tuple[int, int], Fr]


def pmul(a: Poly, b: Poly, cap: int) -> Poly:
    out: Poly = {}
    for (i, j), x in a.items():
        for (k, l), y in b.items():
            if i + k + j + l <= cap:
                key = (i + k, j + l)
                out[key] = out.get(key, Fr(0)) + x * y
    return {k: v for k, v in out.items() if v != 0}


def padd(a: Poly, b: Poly, c: Fr | int = 1) -> Poly:
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, Fr(0)) + c * v
    return {k: v for k, v in out.items() if v != 0}


def lin(a: int, b: int) -> Poly:
    p: Poly = {}
    if a:
        p[(1, 0)] = Fr(a)
    if b:
        p[(0, 1)] = Fr(b)
    return p


ONE: Poly = {(0, 0): Fr(1)}


def total_chern(roots: list[Poly], cap: int) -> Poly:
    c = ONE
    for r in roots:
        c = pmul(c, padd(ONE, r), cap)
    return c


def degree_part(p: Poly, k: int) -> Poly:
    return {key: v for key, v in p.items() if key[0] + key[1] == k}


def inverse(c: Poly, cap: int) -> Poly:
    """1 / c for c = 1 + (higher), truncated."""
    out = ONE
    t = padd(c, ONE, -1)  # c − 1
    term = ONE
    for _ in range(cap):
        term = pmul(term, t, cap)
        out = padd(out, term, -1 if _ % 2 == 0 else 1)
    return out


def integrate(f: Poly, n: int) -> Fr:
    """∫ over G(2, n + 1) (dimension 2(n − 1))."""
    g = pmul(f, {(2, 0): Fr(1), (1, 1): Fr(-2), (0, 2): Fr(1)}, 4 * n)
    return -g.get((n, n), Fr(0)) / 2


def fano_lines(d: int, n: int = 5) -> dict[str, Any]:
    """Chern data of the Fano scheme of lines of a smooth degree-`d` hypersurface in `ℙⁿ` (expected dimension)."""
    dimG = 2 * (n - 1)
    cap = dimG
    x1, x2 = lin(1, 0), lin(0, 1)
    # c(S*) = (1 + x1)(1 + x2); c(Q) = 1 / c(S) with S roots −x1, −x2
    cS = total_chern([lin(-1, 0), lin(0, -1)], cap)
    cQ = inverse(cS, cap)
    rq = n + 1 - 2
    cq = [degree_part(cQ, j) for j in range(rq + 1)]
    # c(T_G) = c(S* ⊗ Q) = Π_i Σ_j c_j(Q) (1 + x_i)^{rq − j}
    cT = ONE
    for xi in (x1, x2):
        fac: Poly = {}
        for j in range(rq + 1):
            pw = ONE
            for _ in range(rq - j):
                pw = pmul(pw, padd(ONE, xi), cap)
            fac = padd(fac, pmul(cq[j], pw, cap))
        cT = pmul(cT, fac, cap)
    # N = Sym^d S*: roots i x1 + (d − i) x2
    cN = total_chern([lin(i, d - i) for i in range(d + 1)], cap)
    top = degree_part(cN, d + 1)
    cF = pmul(cT, inverse(cN, cap), cap)
    dimF = dimG - (d + 1)
    c = [degree_part(cF, k) for k in range(dimF + 1)]

    def num(*ks: int) -> Fr:
        prod_ = ONE
        for k in ks:
            prod_ = pmul(prod_, c[k], cap)
        return integrate(pmul(prod_, top, cap), n)

    out: dict[str, Any] = {"d": d, "n": n, "dim_F": dimF}
    s1 = padd(x1, x2)
    p = ONE
    for _ in range(dimG):
        p = pmul(p, s1, cap)
    out["deg_G"] = str(integrate(p, n))
    if dimF == 2:
        c1sq, c2 = num(1, 1), num(2)
        out.update({"c1^2": str(c1sq), "c2": str(c2), "chi_O": str((c1sq + c2) / 12), "K": f"{9 if d == 5 else '?'}σ1"})
    elif dimF == 4:
        c4, c22, c1c3, c12c2, c14 = num(4), num(2, 2), num(1, 3), num(1, 1, 2), num(1, 1, 1, 1)
        out.update(
            {
                "c4": str(c4),
                "c2^2": str(c22),
                "c1": "0" if c14 == 0 else str(c14),
                "chi_O": str((-c4 + c1c3 + 3 * c22 + 4 * c12c2 - c14) / 720),
            }
        )
    elif dimF == 3:
        out.update({"c1c2": str(num(1, 2)), "chi_O": str(num(1, 2) / 24), "c3": str(num(3))})
    return out


# ---------------------------------------------------------------------------------------------- the cylinder scalar


Poly3 = dict[tuple[int, int, int], Fr]  # ζ^a x1^i x2^j on the line bundle P(S) over G(2, n+1)


def p3mul(a: Poly3, b: Poly3, cap: int) -> Poly3:
    out: Poly3 = {}
    for (u, i, j), x in a.items():
        for (v, k, l), y in b.items():
            if u + v + i + k + j + l <= cap:
                key = (u + v, i + k, j + l)
                out[key] = out.get(key, Fr(0)) + x * y
    return {k: v for k, v in out.items() if v != 0}


def p3add(a: Poly3, b: Poly3, c: Fr | int = 1) -> Poly3:
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, Fr(0)) + c * v
    return {k: v for k, v in out.items() if v != 0}


def p3_inverse(c: Poly3, cap: int) -> Poly3:
    one: Poly3 = {(0, 0, 0): Fr(1)}
    t = p3add(c, one, -1)
    out, term = one, one
    for k in range(cap):
        term = p3mul(term, t, cap)
        out = p3add(out, term, -1 if k % 2 == 0 else 1)
    return out


def complete_h(m: int) -> Poly:
    """h_m(x1, x2) = Σ x1^i x2^{m−i}; h_{−1} = 0."""
    if m < 0:
        return {}
    return {(i, m - i): Fr(1) for i in range(m + 1)}


def q_push(f: Poly3) -> Poly:
    """q_* : ζ^a ↦ h_{a−1}(x1, x2) (P(S) → G, O(−1) ⊂ S, (ζ − x1)(ζ − x2) = 0)."""
    out: Poly = {}
    for (a, i, j), v in f.items():
        for (k, l), w in complete_h(a - 1).items():
            key = (i + k, j + l)
            out[key] = out.get(key, Fr(0)) + v * w
    return {k: v for k, v in out.items() if v != 0}


def cylinder_scalar(d: int, n: int = 5) -> dict[str, Any]:
    """The scalar λ of α^t ∘ g^e ∘ α on H⁴_van of a smooth degree-d hypersurface fourfold (n = 5), e = dim F − 2:
    λ = (T − trace_h) / b_van with T = ∫_I c₃(p^*T_Y − T_q) g^e (Lefschetz trace of the correspondence by the excess
    formula; the fibre of φ : I ×_F I → Y × Y over the diagonal is I) and trace_h = (1/d) Σ_k ∫_F g^e q_*ζ^k q_*ζ^{4−k}."""
    from gaimua.discover.fourfolds import hypersurface_hodge  # noqa: PLC0415

    dimG = 2 * (n - 1)
    cap = dimG + 2
    top = degree_part(total_chern([lin(i, d - i) for i in range(d + 1)], dimG), d + 1)
    dimF = dimG - (d + 1)
    e = dimF - 2
    g: Poly = {(1, 0): Fr(1), (0, 1): Fr(1)}
    ge = ONE
    for _ in range(e):
        ge = pmul(ge, g, cap)

    def intF(f: Poly) -> Fr:
        return integrate(pmul(f, top, dimG), n)

    z: Poly3 = {(1, 0, 0): Fr(1)}
    one: Poly3 = {(0, 0, 0): Fr(1)}
    cTY = one
    for _ in range(n + 1):
        cTY = p3mul(cTY, p3add(one, z), cap)
    cTY = p3mul(cTY, p3_inverse(p3add(one, {(1, 0, 0): Fr(d)}), cap), cap)
    cTq = {(0, 0, 0): Fr(1), (1, 0, 0): Fr(2), (0, 1, 0): Fr(-1), (0, 0, 1): Fr(-1)}
    cE = p3mul(cTY, p3_inverse(cTq, cap), cap)
    c3 = {k: v for k, v in cE.items() if sum(k) == 3}
    ge3 = {(0, i, j): v for (i, j), v in ge.items()}
    T = intF(q_push(p3mul(c3, ge3, cap)))
    tr_h = Fr(0)
    for k in range(5):
        tr_h += intF(pmul(pmul(ge, q_push({(k, 0, 0): Fr(1)}), cap), q_push({(4 - k, 0, 0): Fr(1)}), cap))
    tr_h /= d
    b_van = sum(hypersurface_hodge(d).values())
    lam = (T - tr_h) / b_van
    return {
        "d": d,
        "dim_F": dimF,
        "e": e,
        "lefschetz_trace": str(T),
        "trace_h": str(tr_h),
        "b_van": b_van,
        "lambda": str(lam),
        "nonzero": lam != 0,
    }


def ci_cylinder_scalar(ds: tuple[int, ...]) -> dict[str, Any]:
    """The cylinder scalar for a smooth complete-intersection fourfold Y ⊂ ℙ^{4+r} of multidegree ds (r = len(ds)):
    F = zero locus of ⊕ Sym^{d_i} S* in G(2, 5 + r), e = dim F − 2, c(T_Y) = (1+ζ)^{5+r} / Π (1 + d_i ζ),
    b₄ from χ(Y) = ∫ c₄(T_Y) (odd cohomology vanishes, b₀ = b₂ = b₆ = b₈ = 1), deg = Π d_i."""
    r = len(ds)
    n = 4 + r
    dimG = 2 * (n - 1)
    cap = dimG + 2
    top: Poly = ONE
    for d in ds:
        top = pmul(top, degree_part(total_chern([lin(i, d - i) for i in range(d + 1)], dimG), d + 1), dimG)
    dimF = dimG - sum(d + 1 for d in ds)
    e = dimF - 2
    if e < 0:
        return {"ds": list(ds), "dim_F": dimF, "lambda": None, "reason": "dim F < 2: no cylinder map to H⁴_van"}
    g: Poly = {(1, 0): Fr(1), (0, 1): Fr(1)}
    ge = ONE
    for _ in range(e):
        ge = pmul(ge, g, cap)

    def intF(f: Poly) -> Fr:
        return integrate(pmul(f, top, dimG), n)

    one: Poly3 = {(0, 0, 0): Fr(1)}
    z: Poly3 = {(1, 0, 0): Fr(1)}
    cTY = one
    for _ in range(n + 1):
        cTY = p3mul(cTY, p3add(one, z), cap)
    for d in ds:
        cTY = p3mul(cTY, p3_inverse(p3add(one, {(1, 0, 0): Fr(d)}), cap), cap)
    cTq = {(0, 0, 0): Fr(1), (1, 0, 0): Fr(2), (0, 1, 0): Fr(-1), (0, 0, 1): Fr(-1)}
    cE = p3mul(cTY, p3_inverse(cTq, cap), cap)
    c3 = {k: v for k, v in cE.items() if sum(k) == 3}
    T = intF(q_push(p3mul(c3, {(0, i, j): v for (i, j), v in ge.items()}, cap)))
    deg = 1
    for d in ds:
        deg *= d
    tr_h = (
        sum(
            (
                intF(pmul(pmul(ge, q_push({(k, 0, 0): Fr(1)}), cap), q_push({(4 - k, 0, 0): Fr(1)}), cap))
                for k in range(5)
            ),
            Fr(0),
        )
        / deg
    )
    # χ(Y) = deg · [H⁴] (1 + H)^{n+1} / Π (1 + d_i H)
    ser = [Fr(0)] * 5
    ser[0] = Fr(1)
    from math import comb  # noqa: PLC0415

    num = [Fr(comb(n + 1, k)) for k in range(5)]
    den = [Fr(1)] + [Fr(0)] * 4
    for d in ds:
        inv = [Fr((-d) ** k) for k in range(5)]
        den = [sum(den[i] * inv[k - i] for i in range(k + 1)) for k in range(5)]
    c4 = sum(num[i] * den[4 - i] for i in range(5))
    chi = deg * c4
    b_van = int(chi) - 5
    lam = (T - tr_h) / b_van if b_van else None
    return {
        "ds": list(ds),
        "dim_F": dimF,
        "e": e,
        "chi": str(chi),
        "b_van": b_van,
        "T": str(T),
        "trace_h": str(tr_h),
        "lambda": str(lam) if lam is not None else None,
        "nonzero": lam is not None and lam != 0,
    }
