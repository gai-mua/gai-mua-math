"""The hypergeometric symmetry t ↦ 1/t and its fixed point (plan v20.2, D86): exact linear algebra over ℚ.

For α + 1/2 ≡ β (mod 1) (all α = 1/2, β = 0), the twisted pull-back of the hypergeometric local system by t ↦ 1/t has
the same local monodromies as the system itself (∞ ↔ 0 exchanged, each multiplied by −1). By Levelt's rigidity there
is a unique σ (up to a scalar) with σ A σ⁻¹ = −B and σ B σ⁻¹ = −A, for the Beukers–Heckman pair (A, B). At the fixed
point t = −1 this is the action of the fibre's involution on the motive.

* `sigma(alpha)` — σ, normalized with σ² = 1 if possible (σ² is a scalar; σ preserves S up to a scalar);
* `split(alpha)` — the eigenspaces of σ in V_B = ℚ^n with the restriction of the invariant form λS: ranks,
  discriminants (square classes), diagonal integral representatives, signatures;
* `wall_beta(row, sp)` — at a wall point q of the reduction of t = −1, the Tate part is A = L ⊕ C (L ⊂ S the
  ε-line, C the rank-2 eigenspace). For ℓ ≠ q, A_ℓ ≅ G ⊗ ℚ_ℓ with G = ⟨d_S · (−Δ)⟩ ⊕ C_B a global rational form.
  By the product formula, β(A) = ε_q^crys(A) · ε_∞(G) · ε_q(G).
"""

from __future__ import annotations

from fractions import Fraction as F
from typing import Any

from gaimua.attack import localinv as LI
from gaimua.discover import latmodels as LM
from gaimua.discover import liftform as LF


def _comp(p: list[int]) -> list[list[F]]:
    n = len(p) - 1
    M = [[F(0)] * n for _ in range(n)]
    for i in range(1, n):
        M[i][i - 1] = F(1)
    for i in range(n):
        M[i][n - 1] = F(-p[i])
    return M


def _mm(X: list[list[F]], Y: list[list[F]]) -> list[list[F]]:
    n, m, k = len(X), len(Y[0]), len(Y)
    return [[sum(X[i][t] * Y[t][j] for t in range(k)) for j in range(m)] for i in range(n)]  # pyright: ignore[reportReturnType]


def _nullspace(M: list[list[F]]) -> list[list[F]]:
    rows = [r[:] for r in M]
    m = len(rows[0])
    piv, r = [], 0
    for c in range(m):
        pr = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if pr is None:
            continue
        rows[r], rows[pr] = rows[pr], rows[r]
        rows[r] = [x / rows[r][c] for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                rows[i] = [a - rows[i][c] * b for a, b in zip(rows[i], rows[r], strict=True)]
        piv.append(c)
        r += 1
        if r == len(rows):
            break
    free = [c for c in range(m) if c not in piv]
    out = []
    for f in free:
        v = [F(0)] * m
        v[f] = F(1)
        for i, c in enumerate(piv):
            v[c] = -rows[i][f]
        out.append(v)
    return out


def pair(alpha: list[tuple[int, int]]) -> tuple[list[list[F]], list[list[F]]]:
    pa = LM.alpha_poly(alpha)
    pb = [1]
    for _ in range(len(pa) - 1):
        pb = LM._pmul(pb, [-1, 1])
    return _comp(pa), _comp(pb)


def sigma(alpha: list[tuple[int, int]], variant: int = 0) -> dict[str, Any]:
    """Solve σA = −Bσ, σB = −Aσ (variant 0) or σA = −B⁻¹σ, σB = −A⁻¹σ (variant 1) for σ (n² unknowns)."""
    A, B = pair(alpha)
    n = len(A)
    if variant == 1:
        A2, B2 = LF._inv(B), LF._inv(A)
    else:
        A2, B2 = B, A
    rows = []
    for X, Y in ((A, A2), (B, B2)):  # σ X + Y σ = 0
        for i in range(n):
            for j in range(n):
                row = [F(0)] * (n * n)
                for k in range(n):
                    row[i * n + k] += X[k][j]  # (σX)_{ij} = Σ_k σ_{ik} X_{kj}
                    row[k * n + j] += Y[i][k]  # (Yσ)_{ij} = Σ_k Y_{ik} σ_{kj}
                rows.append(row)
    ns = _nullspace(rows)
    if len(ns) != 1:
        return {"ok": False, "dim": len(ns)}
    v = ns[0]
    S = [[v[i * n + j] for j in range(n)] for i in range(n)]
    sq = _mm(S, S)
    c = sq[0][0]
    scalar = all(sq[i][j] == (c if i == j else 0) for i in range(n) for j in range(n))
    return {"ok": True, "sigma": S, "sigma_sq_scalar": c if scalar else None}


def _eigen(Sg: list[list[F]], lam: F) -> list[list[F]]:
    n = len(Sg)
    M = [[Sg[i][j] - (lam if i == j else 0) for j in range(n)] for i in range(n)]
    return _nullspace(M)


def _restrict(Q: list[list[F]], basis: list[list[F]]) -> list[list[F]]:
    """Gram matrix of Q (as xᵀ Q y) on the basis (column vectors)."""
    k = len(basis)
    n = len(Q)
    return [  # pyright: ignore[reportReturnType]
        [sum(basis[a][i] * Q[i][j] * basis[b][j] for i in range(n) for j in range(n)) for b in range(k)]
        for a in range(k)
    ]


def split(alpha: list[tuple[int, int]], variant: int = 0) -> dict[str, Any]:
    sg = sigma(alpha, variant)
    if not sg["ok"]:
        return sg
    c = sg["sigma_sq_scalar"]
    if c is None or c <= 0:
        return {"ok": False, "why": f"σ² = {c}"}
    r = F(int(round(float(c) ** 0.5)))
    if r * r != c:
        return {"ok": False, "why": f"σ² = {c} is not a rational square"}
    Sg = [[x / r for x in row] for row in sg["sigma"]]
    bh = LF.bh_data(alpha)
    # the invariant form acts as Mᵀ S M = S on row-convention matrices; vectors here are columns of the σ-eigenspace
    # of the transpose action. Use the form matrix lamS with the transpose of σ as the action on the dual basis.
    lamS = [[bh["lambda"] * x for x in row] for row in bh["S"]]
    St = [[Sg[j][i] for j in range(len(Sg))] for i in range(len(Sg))]
    out = {"ok": True, "sigma": [[str(x) for x in row] for row in Sg], "blocks": {}}
    for name, act in (("sigma", Sg), ("sigma_T", St)):
        blocks = {}
        for lam in (F(1), F(-1)):
            E = _eigen(act, lam)
            if not E:
                continue
            G = _restrict(lamS, E)
            dg = LF.LM._det(G) if hasattr(LF, "LM") else None
            diag = _diag(G)
            blocks[str(lam)] = {
                "rank": len(E),
                "det_sqf": LF.sqf(LM._det(G)) if len(E) else None,
                "diag": diag,
                "neg": sum(1 for x in diag if x < 0),
            }
            del dg
        # orthogonality of the two eigenspaces under λS
        Ep, Em = _eigen(act, F(1)), _eigen(act, F(-1))
        cross = [[sum(a[i] * lamS[i][j] * b[j] for i in range(len(a)) for j in range(len(a))) for b in Em] for a in Ep]
        blocks["orthogonal"] = all(x == 0 for row in cross for x in row)
        out["blocks"][name] = blocks
    return out


def _diag(G: list[list[F]]) -> list[int]:
    from gaimua.discover import ahm as AH  # noqa: PLC0415

    return AH.diag_ints(G)


def wall_beta(w: dict[str, Any], dS: int, dC: list[int]) -> dict[str, Any]:
    """β(A) = ε_q^crys(A) · ε_∞(G) · ε_q(G), G = ⟨d_S · (−Δ)⟩ ⊕ C_B (diagonal integral representatives)."""
    q = w["p"]
    lval = LF.sqf(F(dS) * F(-w["E_W_disc"]))
    G = [lval, *dC]
    neg = sum(1 for x in G if x < 0)
    eps_inf = (-1) ** (neg * (neg - 1) // 2)
    eps_q = LI.hasse(tuple(G), q)
    dG = 1
    for x in G:
        dG *= x
    consistent = LF.sqf(F(dG)) == LF.sqf(F(w["dA"]))
    beta = (w["eps_p"] * eps_inf * eps_q) if w.get("eps_p") is not None else None
    return {
        "q": q,
        "t": w["t"],
        "G": G,
        "eps_inf_G": eps_inf,
        "eps_q_G": eps_q,
        "eps_q_crys": w.get("eps_p"),
        "disc_G_equals_dA": consistent,
        "beta": beta,
    }


__all__ = ["invariant_form", "pair", "pair_ab", "sigma", "sigma_ab", "split", "symmetric_scan", "wall_beta", "zigzag"]


# ---------------------------------------------------------------------------------------------- the symmetric scan


def _phi_orbits(mmax: int) -> dict[int, list[F]]:
    from math import gcd  # noqa: PLC0415

    return {m: [F(k, m) for k in range(m) if gcd(k, m) == 1] for m in range(1, mmax + 1)}


def zigzag(alpha: list[F], beta: list[F]) -> dict[str, Any]:
    """Hodge numbers of H(α; β) by the zigzag rule: walk the sorted union; a β lowers the height, an α raises it and
    records its height; h^{p} = #α at height (min + p)."""
    pts = sorted([(float(b), 0) for b in beta] + [(float(a), 1) for a in alpha])
    z, hs = 0, []
    for _, kind in pts:
        if kind == 0:
            z -= 1
        else:
            z += 1
            hs.append(z)
    lo = min(hs)
    w = max(hs) - lo
    h = [0] * (w + 1)
    for x in hs:
        h[x - lo] += 1
    return {"weight": w, "hodge": h}


def symmetric_scan(max_rank: int = 8, mmax: int = 30) -> list[dict[str, Any]]:
    """All hypergeometric data over ℚ of rank ≤ max_rank with β ≡ α + 1/2 (the symmetry t ↦ 1/t): α a union of
    cyclotomic orbits (multiplicities allowed), α ∩ β = ∅."""
    import itertools  # noqa: PLC0415

    orbits = {m: o for m, o in _phi_orbits(mmax).items() if len(o) <= max_rank}
    keys = sorted(orbits)
    out = []
    seen = set()

    def rec(start: int, chosen: list[int], size: int) -> None:
        if size >= 1:
            al = sorted(x for m in chosen for x in orbits[m])
            be = sorted((x + F(1, 2)) % 1 for x in al)
            if not set(al) & set(be):
                key = tuple(al)
                if key not in seen:
                    seen.add(key)
                    zz = zigzag(al, be)
                    out.append(
                        {
                            "alpha_orbits": list(chosen),
                            "alpha": [str(x) for x in al],
                            "beta": [str(x) for x in be],
                            "rank": size,
                            **zz,
                        }
                    )
        for i in range(start, len(keys)):
            m = keys[i]
            if size + len(orbits[m]) <= max_rank:
                rec(i, [*chosen, m], size + len(orbits[m]))

    rec(0, [], 0)
    del itertools
    return out


# ---------------------------------------------------------------------------------------------- general β


def cyc_poly(params: list[F]) -> list[int]:
    """∏ (x − e^{2πi a}) over a Galois-stable multiset of rationals, as integer coefficients (ascending)."""
    return (
        LM.alpha_poly([(a.numerator, a.denominator) if a != 0 else (0, 1) for a in params])
        if all(a != 0 for a in params)
        else _with_zero(params)
    )


def _with_zero(params: list[F]) -> list[int]:
    zeros = sum(1 for a in params if a == 0)
    rest = [a for a in params if a != 0]
    out = LM.alpha_poly([(a.numerator, a.denominator) for a in rest]) if rest else [1]
    for _ in range(zeros):
        out = LM._pmul(out, [-1, 1])
    return out


def pair_ab(alpha: list[F], beta: list[F]) -> tuple[list[list[F]], list[list[F]]]:
    return _comp(cyc_poly(alpha)), _comp(cyc_poly(beta))


def invariant_form(A: list[list[F]], B: list[list[F]]) -> list[list[F]] | None:
    """The symmetric S with AᵀSA = S and BᵀSB = S (unique up to a scalar for an irreducible pair)."""
    n = len(A)
    idx = [(i, j) for i in range(n) for j in range(i, n)]
    rows = []
    for M in (A, B):
        for i in range(n):
            for j in range(i, n):
                row = []
                for u, v in idx:
                    val = M[u][i] * M[v][j] + (M[v][i] * M[u][j] if u != v else 0) - (1 if (u, v) == (i, j) else 0)
                    row.append(F(val))
                rows.append(row)
    ns = _nullspace(rows)
    if len(ns) != 1:
        return None
    v = ns[0]
    S = [[F(0)] * n for _ in range(n)]
    for (u, w), x in zip(idx, v, strict=True):
        S[u][w] = S[w][u] = x
    return S


def sigma_ab(alpha: list[F], beta: list[F]) -> dict[str, Any]:
    """σ with σAσ⁻¹ = −B⁻¹, σBσ⁻¹ = −A⁻¹ (the twisted symmetry t ↦ 1/t when β = α + 1/2), normalized σ² = 1; its
    eigenspaces with the invariant form: ranks, diagonal representatives, signatures, orthogonality."""
    A, B = pair_ab(alpha, beta)
    n = len(A)
    Ai, Bi = LF._inv(A), LF._inv(B)
    rows = []
    for X, Y in ((A, Bi), (B, Ai)):
        for i in range(n):
            for j in range(n):
                row = [F(0)] * (n * n)
                for k in range(n):
                    row[i * n + k] += X[k][j]
                    row[k * n + j] += Y[i][k]
                rows.append(row)
    ns = _nullspace(rows)
    if len(ns) != 1:
        return {"ok": False, "dim": len(ns)}
    v = ns[0]
    Sg = [[v[i * n + j] for j in range(n)] for i in range(n)]
    sq = _mm(Sg, Sg)
    c = sq[0][0]
    if not all(sq[i][j] == (c if i == j else 0) for i in range(n) for j in range(n)) or c <= 0:
        return {"ok": False, "why": "σ² not a positive scalar"}
    r = F(int(round(float(c) ** 0.5)))
    if r * r != c:
        return {"ok": False, "why": f"σ² = {c}"}
    Sg = [[x / r for x in row] for row in Sg]
    S = invariant_form(A, B)
    if S is None:
        return {"ok": False, "why": "no unique invariant form"}
    diagS = _diag(S)
    sgnS = (sum(1 for x in diagS if x > 0), sum(1 for x in diagS if x < 0))
    if sgnS[0] < sgnS[1]:
        S = [[-x for x in row] for row in S]
        diagS = _diag(S)
        sgnS = (sgnS[1], sgnS[0])
    out = {"ok": True, "n": n, "sigma": [[str(x) for x in row] for row in Sg], "form_signature": sgnS, "blocks": {}}
    for lam in (F(1), F(-1)):
        E = _eigen(Sg, lam)
        if not E:
            continue
        G = _restrict(S, E)
        d = _diag(G)
        out["blocks"][str(lam)] = {
            "rank": len(E),
            "diag": d,
            "signature": (sum(1 for x in d if x > 0), sum(1 for x in d if x < 0)),
            "basis": [[str(x) for x in e] for e in E],
            "gram": [[str(x) for x in row] for row in G],
        }
    Ep, Em = _eigen(Sg, F(1)), _eigen(Sg, F(-1))
    out["orthogonal"] = all(sum(a[i] * S[i][j] * b[j] for i in range(n) for j in range(n)) == 0 for a in Ep for b in Em)
    out["A"] = [[str(x) for x in row] for row in A]
    out["B"] = [[str(x) for x in row] for row in B]
    out["S"] = [[str(x) for x in row] for row in S]
    return out
