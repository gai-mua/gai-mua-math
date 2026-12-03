"""Equivariant localization on flag-type worlds (D60, P4.9): a new world builder for the engine.

The worlds are zero loci `X ⊂ M` of sections of homogeneous bundles on a variety `M` with a torus action and isolated
fixed points (Grassmannians, partial flag varieties, projective bundles over them). Every integral is computed by the
Atiyah–Bott formula `∫_M f = Σ_p f(p) / e(T_p M)` with generic integer weights (exact rationals; the answer does not
depend on the weights, which the engine checks with a second choice). This reaches ambient spaces with no simple
Chern-root presentation.

Scalar of a cylinder correspondence (the method of `schubert.cylinder_scalar`, now for any Fano fourfold `Y` cut out in
an ambient homogeneous space `A ⊂ ℙ(W)` with Fano scheme of lines `F` cut out in the variety of lines `M` of `A`):
`λ · b_van = T − tr_amb`, `T = ∫_{I_F} c₃(p^*T_Y − T_q) g^e` (excess formula), `tr_amb` the trace on the ambient part
`H^*(A) → H^*(Y)` (Gram matrices on `Y`), `b_van = χ(Y) − rank of the ambient part`.
"""

from __future__ import annotations

import itertools
from collections.abc import Callable, Iterable
from fractions import Fraction as Fr
from typing import Any


def chern_virtual(plus: list[Fr], minus: list[Fr], k: int) -> Fr:
    """c_k of (⊕ L_plus) − (⊕ L_minus) with the given weights: [t^k] Π(1 + a t) / Π(1 + b t)."""
    ser = [Fr(0)] * (k + 1)
    ser[0] = Fr(1)
    for a in plus:
        for j in range(k, 0, -1):
            ser[j] += ser[j - 1] * a
    for b in minus:
        for j in range(1, k + 1):
            ser[j] -= ser[j - 1] * b
    return ser[k]


def prod(xs: Iterable[Fr]) -> Fr:
    out = Fr(1)
    for x in xs:
        out *= x
    return out


def _rank(M: list[list[Fr]]) -> int:
    from gaimua.discover.refine import _rank as rk  # noqa: PLC0415

    return rk([list(r) for r in M]) if M else 0


def _independent_rows(M: list[list[Fr]]) -> list[int]:
    idx: list[int] = []
    for i in range(len(M)):
        if _rank([M[a] for a in idx + [i]]) > len(idx):
            idx.append(i)
    return idx


def _inv(a: list[list[Fr]]) -> list[list[Fr]]:
    from gaimua.discover.motive import inv  # noqa: PLC0415

    return inv(a)


def trace_on_image(G: list[list[Fr]], M: list[list[Fr]]) -> tuple[Fr, int]:
    """Trace of a correspondence on the image of a family of classes, from the Gram matrix G (classes × dual classes)
    and M (correspondence applied, paired with dual classes)."""
    idx = _independent_rows(G)
    if not idx:
        return Fr(0), 0
    cols = _independent_rows([list(c) for c in zip(*G)])  # noqa: B905
    Gs = [[G[a][b] for b in cols] for a in idx]
    Ms = [[M[a][b] for b in cols] for a in idx]
    Gi = _inv(Gs)
    return sum((Ms[a][b] * Gi[b][a] for a in range(len(idx)) for b in range(len(idx))), Fr(0)), len(idx)


# ---------------------------------------------------------------------------------------------- lines in ℙⁿ


def scalar_projective(n: int, ds: list[int], w: list[int]) -> dict[str, Any]:
    """Complete intersection Y ⊂ ℙⁿ of multidegree ds: lines M = G(2, n+1), I_M = P(S)."""
    W = [Fr(x) for x in w]
    pts = []
    for i, j in itertools.combinations(range(n + 1), 2):
        nF = [-(a * W[i] + (d - a) * W[j]) for d in ds for a in range(d + 1)]
        tM = [W[b] - W[a] for a in (i, j) for b in range(n + 1) if b not in (i, j)]
        for m in (i, j):
            o = j if m == i else i
            pts.append(
                {
                    "line": (i, j),
                    "tM": tM,
                    "tq": [W[o] - W[m]],
                    "tY_plus": [W[b] - W[m] for b in range(n + 1) if b != m],
                    "tY_minus": [-d * W[m] for d in ds],
                    "nF": nF,
                    "g": -(W[i] + W[j]),
                    "h": -W[m],
                }
            )
    e = 2 * (n - 1) - sum(d + 1 for d in ds) - 2
    T = Fr(0)
    for P in pts:
        c3 = chern_virtual(P["tY_plus"], P["tY_minus"] + P["tq"], 3)
        T += c3 * P["g"] ** e * prod(P["nF"]) / prod(P["tM"] + P["tq"])
    lines: dict[tuple[int, int], list[dict[str, Any]]] = {}
    for P in pts:
        lines.setdefault(P["line"], []).append(P)

    def alpha(k: int, L: list[dict[str, Any]]) -> Fr:
        return sum((P["h"] ** k / P["tq"][0] for P in L), Fr(0))

    deg = prod(Fr(d) for d in ds)
    tr = Fr(0)
    for k in range(5):
        for L in lines.values():
            tr += L[0]["g"] ** e * alpha(k, L) * alpha(4 - k, L) * prod(L[0]["nF"]) / prod(L[0]["tM"])
    tr /= deg
    chi = Fr(0)
    for m in range(n + 1):
        tP = [W[b] - W[m] for b in range(n + 1) if b != m]
        chi += chern_virtual(tP, [-d * W[m] for d in ds], 4) * prod(-d * W[m] for d in ds) / prod(tP)
    b_van = chi - 5
    return {
        "ds": ds,
        "dim_F": e + 2,
        "T": T,
        "tr_amb": tr,
        "chi": chi,
        "b_van": b_van,
        "lambda": (T - tr) / b_van if b_van else None,
    }


# ---------------------------------------------------------------------------------------------- lines in G(2, 5): GM fourfolds


def gm_scalar(w: list[int]) -> dict[str, Any]:
    """GM fourfold Y = G(2,5) ∩ H ∩ Q ⊂ ℙ⁹. Lines of G(2,5): flags V1 ⊂ V3 (M = Fl(1,3;5), dim 8), the line
    {V2 : V1 ⊂ V2 ⊂ V3} = P(V3/V1). Fixed points of I_M: (i | {j,k} | m ∈ {j,k}), V2 = span(e_i, e_m).
    T_Fl = Hom(V1, V3/V1) ⊕ Hom(V3, V/V3); T_q = Hom(L, (V3/V1)/L); T_{G(2,5)} at V2 = Hom(V2, V/V2); O_G(1) at V2 =
    ∧²V2*; N_F = (V1* ⊗ (V3/V1)*) ⊕ (V1*² ⊗ Sym²(V3/V1)*) (H and Q on the line); g = c1 of the dual of V1 ⊗ V3/V1 (the
    plane of the line in ∧²V)."""
    W = [Fr(x) for x in w]
    pts = []
    for i in range(5):
        for j, k in itertools.combinations([a for a in range(5) if a != i], 2):
            rest = [b for b in range(5) if b not in (i, j, k)]
            tFl = [W[j] - W[i], W[k] - W[i]] + [W[b] - W[a] for a in (i, j, k) for b in rest]
            nF = [
                -(W[i] + W[j]),
                -(W[i] + W[k]),
                -(2 * W[i] + 2 * W[j]),
                -(2 * W[i] + W[j] + W[k]),
                -(2 * W[i] + 2 * W[k]),
            ]
            for m in (j, k):
                o = k if m == j else j
                V2 = (i, m)
                o1 = -(W[i] + W[m])
                pts.append(
                    {
                        "flag": (i, j, k),
                        "tM": tFl,
                        "tq": [W[o] - W[m]],
                        "tY_plus": [W[b] - W[a] for a in V2 for b in range(5) if b not in V2],
                        "tY_minus": [o1, 2 * o1],
                        "nF": nF,
                        "g": -(2 * W[i] + W[j] + W[k]),
                        "s1": o1,
                        "s11": W[i] * W[m],
                    }
                )
    e = 8 - 5 - 2
    T = Fr(0)
    for P in pts:
        c3 = chern_virtual(P["tY_plus"], P["tY_minus"] + P["tq"], 3)
        T += c3 * P["g"] ** e * prod(P["nF"]) / prod(P["tM"] + P["tq"])
    fixedG = list(itertools.combinations(range(5), 2))

    def intY(fn: Callable[[Fr, Fr], Fr]) -> Fr:
        tot = Fr(0)
        for a, b in fixedG:
            tG = [W[c] - W[x] for x in (a, b) for c in range(5) if c not in (a, b)]
            s1, s11 = -(W[a] + W[b]), W[a] * W[b]
            tot += fn(s1, s11) * s1 * 2 * s1 / prod(tG)
        return tot

    basis: dict[int, list[Callable[[Fr, Fr], Fr]]] = {
        0: [lambda s1, s11: Fr(1)],
        2: [lambda s1, s11: s1],
        4: [lambda s1, s11: s1 * s1, lambda s1, s11: s11],
        6: [lambda s1, s11: s1**3, lambda s1, s11: s1 * s11],
        8: [lambda s1, s11: s1**4],
    }
    flags: dict[tuple[int, int, int], list[dict[str, Any]]] = {}
    for P in pts:
        flags.setdefault(P["flag"], []).append(P)

    def alpha(fn: Callable[[Fr, Fr], Fr], L: list[dict[str, Any]]) -> Fr:
        return sum((fn(P["s1"], P["s11"]) / P["tq"][0] for P in L), Fr(0))

    def corr(fa: Callable[[Fr, Fr], Fr], fb: Callable[[Fr, Fr], Fr]) -> Fr:
        tot = Fr(0)
        for L in flags.values():
            tot += L[0]["g"] ** e * alpha(fa, L) * alpha(fb, L) * prod(L[0]["nF"]) / prod(L[0]["tM"])
        return tot

    tr = Fr(0)
    ranks = {}
    for k, B in basis.items():
        Bd = basis[8 - k]
        G = [[intY(lambda s1, s11, fa=fa, fb=fb: fa(s1, s11) * fb(s1, s11)) for fb in Bd] for fa in B]
        M = [[corr(fa, fb) for fb in Bd] for fa in B]
        t, r = trace_on_image(G, M)
        tr += t
        ranks[k] = r
    chi = Fr(0)
    for a, b in fixedG:
        tG = [W[c] - W[x] for x in (a, b) for c in range(5) if c not in (a, b)]
        s1 = -(W[a] + W[b])
        chi += chern_virtual(tG, [s1, 2 * s1], 4) * s1 * 2 * s1 / prod(tG)
    b_van = chi - sum(ranks.values())
    return {
        "dim_F": 3,
        "e": e,
        "T": T,
        "tr_amb": tr,
        "chi": chi,
        "ambient_ranks": ranks,
        "b_van": b_van,
        "lambda": (T - tr) / b_van if b_van else None,
    }
