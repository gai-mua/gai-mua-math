"""The lift-form channel (plan v16.1 Y5/Y8): domain library for hypergeometric families with a lift to characteristic 0.

A member X_t over F_p of a family defined over ℤ lifts (t̃ ∈ ℤ_p), and for ℓ ≠ p the ℓ-adic cohomology of the special
fibre is that of the lift (smooth proper base change), hence the Betti cohomology ⊗ ℚ_ℓ. The invariant part V is an
irreducible hypergeometric local system, so its intersection form is the unique monodromy-invariant symmetric form S
of the hypergeometric group (Beukers–Heckman), times a rational λ. λ is fixed by one known self-intersection: the
vanishing cycle δ at the conifold point has δ² = 2 (even dimension 4), and the invariant part of the conifold fibre has
N = 6⁴ nodes (a square), so λ ≡ 2 / S(δ, δ) modulo squares, δ spanning the image of R − 1, R = A⁻¹B the
pseudo-reflection.

Consequences at a member with Frobenius data (Tate part A, non-Tate part W, F-invariant on both, orthogonal):
* d(W_ℓ) ≡ det N for every ℓ ≠ p, where N is any F-invariant symmetric form on W (they differ by elements of the
  fixed field E⁰, whose norms are squares in det);
* d(A) ≡ d(V)·det N in ℚ^×/ℚ^×² (a rational number that is a square at every ℓ ≠ p is a square, Dirichlet: the
  argument of SpinorTate.pos_of_local_squares), and d(V) ≡ λ det S — **the sign and class of d(A) are computed**;
* ε_ℓ(A) = κ_ℓ · η_ℓ, κ_ℓ = ε_ℓ(λS) ε_ℓ(N) (d(A), det N)_ℓ computable, η_ℓ = (μ_ℓ, −det N)_ℓ the norm class of the
  local hermitian form on W (μ_ℓ ∈ ℚ_ℓ^× / N(E_ℓ^×)); η_ℓ = 1 when ℓ splits in E_W = ℚ(√−det N).

`check_generic(rows)` tests the computed sign of d(A) on generic members (A of rank 1): the Hodge-type sign predicts
d(A) > 0 at every one of them. It is the experiment that grounds the channel before it is used at a wall.
"""

from __future__ import annotations

from fractions import Fraction as F
from typing import Any

from gaimua.attack import localinv as LI
from gaimua.discover import latmodels as LM


def _mat_mul(X: list[list[F]], Y: list[list[F]]) -> list[list[F]]:
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))] for i in range(len(X))]  # pyright: ignore[reportReturnType]


def _inv(M: list[list[F]]) -> list[list[F]]:
    n = len(M)
    A = [list(r) + [F(1) if i == j else F(0) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                A[r] = [a - A[r][c] * b for a, b in zip(A[r], A[c], strict=True)]
    return [r[n:] for r in A]


def _comp(p: list[int]) -> list[list[F]]:
    n = len(p) - 1
    M = [[F(0)] * n for _ in range(n)]
    for i in range(1, n):
        M[i][i - 1] = F(1)
    for i in range(n):
        M[i][n - 1] = F(-p[i])
    return M


_BH_CACHE: dict[Any, dict[str, Any]] = {}


def bh_data(alpha: list[tuple[int, int]] | None = None) -> dict[str, Any]:
    """The lift form of the family (cached by α: it does not depend on the member)."""
    key = tuple(alpha) if alpha else None
    if key not in _BH_CACHE:
        _BH_CACHE[key] = _bh_data(alpha)
    return _BH_CACHE[key]


def _bh_data(alpha: list[tuple[int, int]] | None = None) -> dict[str, Any]:
    bh = LM.bh_lattice(alpha)
    S = [[F(x) for x in r] for r in bh["form"]]
    pa = LM.alpha_poly(alpha or LM.D6_ALPHA)
    pb = [1]
    for _ in range(len(pa) - 1):
        pb = LM._pmul(pb, [-1, 1])
    A, B = _comp(pa), _comp(pb)
    R = _mat_mul(_inv(A), B)
    n = len(S)
    D = [[R[i][j] - (1 if i == j else 0) for j in range(n)] for i in range(n)]
    col = next(j for j in range(n) if any(D[i][j] != 0 for i in range(n)))
    delta = [D[i][col] for i in range(n)]
    rank1 = all(D[i][j] * delta[k] == D[k][j] * delta[i] for i in range(n) for j in range(n) for k in range(n))
    sdd = sum(delta[i] * S[i][j] * delta[j] for i in range(n) for j in range(n))
    lam = F(2) / sdd
    detS = LM._det(S)
    return {
        "S": S,
        "delta": delta,
        "S(delta,delta)": sdd,
        "lambda": lam,
        "det_S": detS,
        "reflection_rank_one": rank1,
        "dV": lam**n * detS,
    }


def invariant_forms(C: list[list[F]]) -> list[list[list[F]]]:
    """A basis of the symmetric N with Cᵀ N C = N."""
    n = len(C)
    idx = [(i, j) for i in range(n) for j in range(i, n)]
    rows = []
    for i in range(n):
        for j in range(i, n):
            row = []
            for u, v in idx:
                val = C[u][i] * C[v][j] + (C[v][i] * C[u][j] if u != v else 0) - (1 if (u, v) == (i, j) else 0)
                row.append(F(val))
            rows.append(row)
    m = len(idx)
    Rm = [r[:] for r in rows]
    piv, r = [], 0
    for c in range(m):
        pr = next((i for i in range(r, len(Rm)) if Rm[i][c] != 0), None)
        if pr is None:
            continue
        Rm[r], Rm[pr] = Rm[pr], Rm[r]
        Rm[r] = [x / Rm[r][c] for x in Rm[r]]
        for i in range(len(Rm)):
            if i != r and Rm[i][c] != 0:
                Rm[i] = [a - Rm[i][c] * b for a, b in zip(Rm[i], Rm[r], strict=True)]
        piv.append(c)
        r += 1
    free = [c for c in range(m) if c not in piv]
    out = []
    for f0 in free:
        v = [F(0)] * m
        v[f0] = F(1)
        for i, c in enumerate(piv):
            v[c] = -Rm[i][f0]
        N = [[F(0)] * n for _ in range(n)]
        for (u, w), x in zip(idx, v, strict=True):
            N[u][w] = N[w][u] = x
        out.append(N)
    return out


def w_poly(row: dict[str, Any]) -> list[F]:
    return [F(x) for x in row["non_tate"]]


def w_companion(row: dict[str, Any]) -> list[list[F]]:
    c = w_poly(row)  # palindromic, monic: ascending or descending is the same
    n = len(c) - 1
    M = [[F(0)] * n for _ in range(n)]
    for i in range(1, n):
        M[i][i - 1] = F(1)
    for i in range(n):
        M[i][n - 1] = -c[i]
    return M


def det_N(row: dict[str, Any]) -> dict[str, Any]:
    C = w_companion(row)
    basis = invariant_forms(C)
    dets = []
    for coeffs in ([1] + [0] * (len(basis) - 1), [1] + [2] * (len(basis) - 1), [3] + [-1] * (len(basis) - 1)):
        N = [
            [sum(a * B[i][j] for a, B in zip(coeffs, basis, strict=True)) for j in range(len(C))] for i in range(len(C))
        ]
        d = LM._det(N)  # pyright: ignore[reportArgumentType]
        if d != 0:
            dets.append(d)
    classes = {sqf(d) for d in dets}
    return {
        "dim_forms": len(basis),
        "dets": [str(d) for d in dets],
        "class": classes.pop() if len(classes) == 1 else None,
        "consistent": len(classes) <= 1,
    }


def sqf(x: F) -> int:
    n = x.numerator * x.denominator
    s = -1 if n < 0 else 1
    n = abs(n)
    out, d = 1, 2
    while d * d <= n:
        while n % (d * d) == 0:
            n //= d * d
        if n % d == 0:
            out *= d
            n //= d
        d += 1
    return s * out * n


def dA_class(row: dict[str, Any], bh: dict[str, Any]) -> dict[str, Any]:
    dn = det_N(row)
    if dn["class"] is None:
        return {"ok": False, "det_N": dn}
    dV = sqf(bh["dV"])
    return {"ok": True, "dV": dV, "dN": dn["class"], "dA": sqf(F(dV * dn["class"])), "E_W_disc": -dn["class"]}


def check_generic(rows: list[dict[str, Any]], bh: dict[str, Any]) -> dict[str, Any]:
    gen = [r for r in rows if r.get("ok") and r.get("m") == 1 and len(r["non_tate"]) == 5]
    signs: dict[int, int] = {}
    bad = []
    for r in gen:
        d = dA_class(r, bh)
        if not d["ok"]:
            bad.append((r["p"], r["t"]))
            continue
        s = 1 if d["dA"] > 0 else -1
        signs[s] = signs.get(s, 0) + 1
    return {
        "generic": len(gen),
        "sign_counts": signs,
        "undetermined": bad[:5],
        "all_positive": signs.get(-1, 0) == 0 and signs.get(1, 0) > 0,
    }


def hasse_of_form(M: list[list[F]], l: int) -> int:
    """ε_ℓ of a rational symmetric form, by diagonalization (integral representatives of the diagonal)."""
    n = len(M)
    A = [r[:] for r in M]
    diag: list[F] = []
    for c in range(n):
        if A[c][c] == 0:
            k = next((j for j in range(c + 1, n) if A[c][j] != 0), None)
            if k is None:
                diag.append(F(0))
                continue
            for j in range(n):
                A[c][j] += A[k][j]
            for j in range(n):
                A[j][c] += A[j][k]
        d = A[c][c]
        diag.append(d)
        for r in range(c + 1, n):
            f = A[r][c] / d
            for j in range(c, n):
                A[r][j] -= f * A[c][j]
            for j in range(c, n):
                A[j][r] = A[r][j]
    ints = tuple(sqf(x) for x in diag)
    return LI.hasse(ints, l)


def kappa(row: dict[str, Any], bh: dict[str, Any], l: int) -> dict[str, Any]:
    C = w_companion(row)
    N = invariant_forms(C)[0]
    d = dA_class(row, bh)
    lamS = [[bh["lambda"] * x for x in r] for r in bh["S"]]
    eV, eN = hasse_of_form(lamS, l), hasse_of_form(N, l)
    hs = LI.hilbert(d["dA"], d["dN"], l)
    return {"l": l, "eps_V": eV, "eps_N": eN, "hilbert_dA_dN": hs, "kappa": eV * eN * hs, "dA": d["dA"], "dN": d["dN"]}


def constrained(row: dict[str, Any], bh: dict[str, Any], l: int) -> dict[str, Any]:
    """The local lattice models at ℓ that also satisfy the lift-form constraints: d(A) and d(V) in their computed
    classes and ε_ℓ(V) = ε_ℓ(λS). Returns the values of ε_ℓ(A) they realize, with a certificate pair if two remain."""
    m = LM.models(row, l)
    d = dA_class(row, bh)
    lamS = [[bh["lambda"] * x for x in r] for r in bh["S"]]
    eV = hasse_of_form(lamS, l)
    want_dA = list(LI.sq_class(d["dA"], l))
    want_dV = LI.sq_class(d["dV"], l)
    keep = []
    for x in m["kept"]:
        G = [[F(y) for y in r] for r in x["gram"]]
        if x["dA_class"] != want_dA:
            continue
        dv = LM._det(G)
        if LI.sq_class(sqf(dv), l) != want_dV:
            continue
        if hasse_of_form(G, l) != eV:
            continue
        keep.append(x)
    vals = sorted({x["eps_l_A"] for x in keep})
    pair = None
    if len(vals) == 2:
        pair = {
            "plus": next(x for x in keep if x["eps_l_A"] == 1),
            "minus": next(x for x in keep if x["eps_l_A"] == -1),
        }
    return {
        "l": l,
        "models": len(m["kept"]),
        "constrained": len(keep),
        "values": vals,
        "certificate": pair,
        "eps_V": eV,
        "dA": d["dA"],
        "dV": d["dV"],
        "verdict": "decided" if len(vals) == 1 else ("invisible" if len(vals) == 2 else "no model"),
    }


def splits(disc: int, l: int) -> str:
    """Behaviour of ℓ in ℚ(√disc): 'split', 'inert' or 'ramified'."""
    if l == 2:
        if disc % 2 == 0:
            return "ramified"
        m = disc % 8
        return "split" if m == 1 else ("inert" if m == 5 else "ramified")
    if disc % l == 0:
        return "ramified"
    return "split" if pow(disc % l, (l - 1) // 2, l) == 1 else "inert"


__all__ = [
    "bh_data",
    "check_generic",
    "dA_class",
    "det_N",
    "hasse_of_form",
    "invariant_forms",
    "kappa",
    "splits",
    "sqf",
]
