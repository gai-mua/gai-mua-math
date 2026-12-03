"""Local lattice models of a Frobenius isometry (plan v16.1 Y5, the integral-lattice channel): domain library.

At an odd prime ℓ ∤ p·|G|, the ℓ-adic cohomology of the invariant part is a unimodular ℤ_ℓ-lattice Λ with an isometry
F (Frobenius / p²) whose characteristic polynomial is known from the point counts. Write V = E₊ ⊕ E₋ ⊕ W for the
eigenspaces of F (eigenvalue +1, −1, and the rank-2 non-Tate part W with polynomial u² + c u + 1). The Tate part is
A = E₊ ⊕ E₋. The question of a leaf ε_ℓ(A): do the known channel data (characteristic polynomial, unimodularity,
the discriminant class of A at ℓ) fix the Hasse invariant of A at ℓ?

`models(row, ℓ)` builds explicit local models and reports the values of ε_ℓ(A) they realize:
* forms: diagonal on E₊ and E₋, and λ·N on W, where N spans the F-invariant symmetric forms on W (computed by
  linear algebra, made ℓ-primitive) and λ runs over ℓ^k·{1, n}, k ∈ {−1, 0, 1};
* lattices: the standard lattice in eigen-coordinates, or that lattice glued by one vector g = (e_i + s·w)/ℓ, where
  e_i is a basis vector of E₊ (resp. E₋) and w spans ker(C ∓ 1) mod ℓ — F(g) ∓ g ∈ L_W, so the glued lattice is
  F-stable;
* a model is kept when its Gram matrix is ℓ-integral with ℓ-unit determinant (unimodular).

A **certificate** is a pair of kept models with the same characteristic polynomial (by construction), the same
discriminant class of A and of V at ℓ, and opposite ε_ℓ(A). It is explicit (matrices over ℚ) and checkable.
When no pair exists in the searched class, the channel says so (`no pair in class`); that is not a determination.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import product
from typing import Any

from gaimua.attack import localinv as LI


def _nonres(l: int) -> int:
    return next(x for x in range(2, l) if pow(x, (l - 1) // 2, l) == l - 1)


def _vl(x: F, l: int) -> int:
    if x == 0:
        return 10**6
    v, n, d = 0, x.numerator, x.denominator
    while n % l == 0:
        n //= l
        v += 1
    while d % l == 0:
        d //= l
        v -= 1
    return v


def _det(M: list[list[F]]) -> F:
    A = [r[:] for r in M]
    n, d = len(A), F(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            A[r] = [x - f * y for x, y in zip(A[r], A[c], strict=True)]
    return d


def companion(c: F) -> list[list[F]]:
    """F on W in the basis (e, Fe): F e = Fe, F(Fe) = −e − c·Fe (u² + c u + 1)."""
    return [[F(0), F(-1)], [F(1), -c]]


def invariant_form(C: list[list[F]]) -> list[list[F]]:
    """A nonzero symmetric N with Cᵀ N C = N (the invariant forms of an irreducible isometry of rank 2)."""

    # unknowns x, y, z of N = [[x, y], [y, z]]; equations from Cᵀ N C − N = 0
    def apply(x: F, y: F, z: F) -> list[F]:
        N = [[x, y], [y, z]]
        R = [
            [sum(C[k][i] * N[k][l] * C[l][j] for k in range(2) for l in range(2)) - N[i][j] for j in range(2)]
            for i in range(2)
        ]
        return [R[0][0], R[0][1], R[1][1]]

    cols = [apply(F(1), F(0), F(0)), apply(F(0), F(1), F(0)), apply(F(0), F(0), F(1))]
    M = [[cols[j][i] for j in range(3)] for i in range(3)]
    # kernel of the 3×3 matrix M by elimination
    A = [r[:] for r in M]
    piv_cols, r = [], 0
    for c in range(3):
        p = next((i for i in range(r, 3) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        A[r] = [x / A[r][c] for x in A[r]]
        for i in range(3):
            if i != r and A[i][c] != 0:
                A[i] = [a - A[i][c] * b for a, b in zip(A[i], A[r], strict=True)]
        piv_cols.append(c)
        r += 1
    free = [c for c in range(3) if c not in piv_cols]
    if not free:
        raise ValueError("no invariant form")
    v = [F(0)] * 3
    v[free[0]] = F(1)
    for i, c in enumerate(piv_cols):
        v[c] = -A[i][free[0]]
    x, y, z = v
    return [[x, y], [y, z]]


def kernel_mod(C: list[list[F]], s: int, l: int) -> list[int] | None:
    """An integral w with (C − s)w ≡ 0 mod ℓ, w ≢ 0."""
    for a, b in ((1, 0), (0, 1)) + tuple((1, k) for k in range(1, l)):
        w = [F(a), F(b)]
        img = [sum(C[i][j] * w[j] for j in range(2)) - s * w[i] for i in range(2)]
        if all(_vl(x, l) >= 1 for x in img):
            return [a, b]
    return None


def shape(row: dict[str, Any]) -> tuple[int, int, F]:
    cyc = row.get("cyclotomic", {})
    a = cyc.get("1", 0) + (1 if row["eps"] == 1 else 0)
    b = cyc.get("2", 0) + (1 if row["eps"] == -1 else 0)
    W = [F(x) for x in row["non_tate"]]
    return a, b, W[1]


def _primitive(N: list[list[F]], l: int) -> list[list[F]]:
    v = min(_vl(x, l) for r in N for x in r if x != 0)
    sc = F(l) ** (-v)
    return [[x * sc for x in r] for r in N]


def _gram(B: list[list[F]], basis: list[list[F]]) -> list[list[F]]:
    n = len(B)
    return [  # pyright: ignore[reportReturnType]
        [sum(u[i] * B[i][j] * v[j] for i in range(n) for j in range(n) if u[i] and v[j]) for v in basis] for u in basis
    ]


def models(row: dict[str, Any], l: int, max_models: int = 4000) -> dict[str, Any]:
    """Unimodular F-stable local models, by construction (the glue condition is solved, not sampled):
    * no glue — every diagonal entry a unit class, λN unimodular;
    * one glue of index ℓ between e_i ∈ E± and the F-fixed (resp. anti-fixed) direction w of L_W mod ℓ — λN with
      v_ℓ(det) = 1, x_i = ℓ·u_i where u_i ≡ −λN(w, w)/ℓ (mod ℓ) is forced by B(g, g) ∈ ℤ_ℓ, the other entries units."""
    a, b, c = shape(row)
    C = companion(c)
    N = _primitive(invariant_form(C), l)
    n = _nonres(l)
    dim = a + b + 2
    detN = N[0][0] * N[1][1] - N[0][1] ** 2
    kept, tried = [], 0

    def consider(diag: list[int], lam: F, glue: tuple[int, list[int]] | None, name: str) -> None:
        nonlocal tried
        tried += 1
        B = [[F(0)] * dim for _ in range(dim)]
        for i, x in enumerate(diag):
            B[i][i] = F(x)
        for i in range(2):
            for j in range(2):
                B[a + b + i][a + b + j] = lam * N[i][j]
        basis = [[F(1) if k == j else F(0) for k in range(dim)] for j in range(dim)]
        if glue is not None:
            gi, w = glue
            g = [F(0)] * dim
            g[gi] = F(1, l)
            g[a + b], g[a + b + 1] = F(w[0], l), F(w[1], l)
            basis[gi] = g
        G = _gram(B, basis)
        if any(_vl(x, l) < 0 for r in G for x in r):
            return
        d = _det(G)
        if _vl(d, l) != 0:
            return
        eps = LI.hasse(tuple(diag), l)
        dA = 1
        for x in diag:
            dA *= x
        du = d.numerator * pow(d.denominator, -1, l) % l
        kept.append(
            {
                "diag": diag,
                "lambda": str(lam),
                "glue": name,
                "eps_l_A": eps,
                "dA_class": list(LI.sq_class(dA, l)),
                "dV_class": LI.legendre(du, l),
                "gram": [[str(x) for x in r] for r in G],
            }
        )

    units = [1, n]
    # no glue: λN unimodular
    for lam in (F(1), F(n), F(l), F(l * n), F(1, l), F(n, l)):
        if _vl(lam * lam * detN, l) == 0:
            for diag in product(units, repeat=a + b):
                consider(list(diag), lam, None, "none")
    # one glue of index ℓ
    for s, rng in ((1, range(a)), (-1, range(a, a + b))):
        w = kernel_mod(C, s, l)
        if w is None:
            continue
        for lam in (F(1), F(n), F(l), F(l * n), F(1, l), F(n, l)):
            if _vl(lam * lam * detN, l) != 1:
                continue
            Nww = lam * sum(F(w[i]) * N[i][j] * F(w[j]) for i in range(2) for j in range(2))
            if _vl(Nww, l) != 1:
                continue
            q = Nww / l
            u = int((-q.numerator * pow(q.denominator, -1, l)) % l)
            for i in rng:
                others = [k for k in range(a + b) if k != i]
                for rest in product(units, repeat=len(others)):
                    diag = [0] * (a + b)
                    diag[i] = l * u
                    for k, x in zip(others, rest, strict=True):
                        diag[k] = x
                    consider(diag, lam, (i, w), f"E{'+' if s == 1 else '-'}·e{i}")
            if len(kept) >= max_models:
                break
    groups: dict[str, set[int]] = {}
    for m in kept:
        groups.setdefault(f"{m['dA_class']}|{m['dV_class']}", set()).add(m["eps_l_A"])
    pair = None
    for key, vals in groups.items():
        if len(vals) == 2:
            m1 = next(m for m in kept if f"{m['dA_class']}|{m['dV_class']}" == key and m["eps_l_A"] == 1)
            m2 = next(m for m in kept if f"{m['dA_class']}|{m['dV_class']}" == key and m["eps_l_A"] == -1)
            pair = {"same_data": key, "model_plus": m1, "model_minus": m2}
            break
    det_groups = {k: sorted(v) for k, v in groups.items()}
    return {
        "l": l,
        "shape": {"E+": a, "E-": b, "c": str(c)},
        "N": [[str(x) for x in r] for r in N],
        "v_det_N": _vl(detN, l),
        "tried": tried,
        "unimodular_models": len(kept),
        "values": sorted({m["eps_l_A"] for m in kept}),
        "groups": det_groups,
        "certificate": pair,
        "kept": [
            {k: m[k] for k in ("diag", "lambda", "glue", "eps_l_A", "dA_class", "dV_class", "gram")} for m in kept
        ],
        "verdict": (
            "invisible: two unimodular models with the same data and opposite ε_ℓ(A)"
            if pair
            else ("constant in the searched class (evidence, not a proof)" if kept else "no model in class")
        ),
    }


def _pmul(p: list[int], q: list[int]) -> list[int]:
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r


def _pdiv(p: list[int], q: list[int]) -> list[int]:
    p = list(p)
    out = [0] * (len(p) - len(q) + 1)
    for k in range(len(out) - 1, -1, -1):
        c = p[k + len(q) - 1] // q[-1]
        out[k] = c
        for i, x in enumerate(q):
            p[k + i] -= c * x
    assert all(x == 0 for x in p[: len(q) - 1]), "not divisible"
    return out


def cyclotomic(d: int) -> list[int]:
    """Φ_d, ascending integer coefficients."""
    num = [-1] + [0] * (d - 1) + [1]
    for e in range(1, d):
        if d % e == 0:
            num = _pdiv(num, cyclotomic(e))
    return num


def alpha_poly(alpha: list[tuple[int, int]]) -> list[int]:
    """∏_α (x − e^{2πiα}) for a Galois-stable multiset α of rationals, as a product of cyclotomic polynomials."""
    from math import gcd as _g  # noqa: PLC0415

    red = sorted((a // _g(a, d), d // _g(a, d)) for a, d in alpha)
    out = [1]
    left = list(red)
    while left:
        a, d = left[0]
        orbit = [(k, d) for k in range(1, d + 1) if _g(k, d) == 1] if d > 1 else [(1, 1)]
        orbit = [(k % d if d > 1 else 0, d) for k, _ in orbit] if d == 1 else orbit
        for x in orbit:
            if x not in left:
                raise ValueError(f"α is not Galois-stable at denominator {d}")
            left.remove(x)
        out = _pmul(out, cyclotomic(d))
    return out


D6_ALPHA = [(k, 6) for k in range(1, 6)]


def bh_lattice(alpha: list[tuple[int, int]] | None = None) -> dict[str, Any]:
    """Beukers–Heckman: the invariant symmetric form of the hypergeometric group with parameters α (default the
    Dwork-6 family) and β = 0, generated by the companion matrices of the two polynomials, on ℤ^n."""
    pa = alpha_poly(alpha or D6_ALPHA)
    n = len(pa) - 1
    pb = [1]
    for _ in range(n):
        pb = _pmul(pb, [-1, 1])

    def comp(p: list[int]) -> list[list[F]]:
        M = [[F(0)] * n for _ in range(n)]
        for i in range(1, n):
            M[i][i - 1] = F(1)
        for i in range(n):
            M[i][n - 1] = F(-p[i])
        return M

    A, B = comp(pa), comp(pb)
    # unknown symmetric S (15 entries) with AᵀSA = S, BᵀSB = S
    idx = [(i, j) for i in range(n) for j in range(i, n)]
    rows = []
    for M in (A, B):
        for i in range(n):
            for j in range(i, n):
                row = []
                for u, v in idx:
                    S = [[F(0)] * n for _ in range(n)]
                    S[u][v] = S[v][u] = F(1)
                    val = sum(M[k][i] * S[k][l2] * M[l2][j] for k in range(n) for l2 in range(n)) - S[i][j]
                    row.append(val)
                rows.append(row)
    m = len(idx)
    Rm = [r[:] for r in rows]
    piv, r = [], 0
    for cidx in range(m):
        pr = next((i for i in range(r, len(Rm)) if Rm[i][cidx] != 0), None)
        if pr is None:
            continue
        Rm[r], Rm[pr] = Rm[pr], Rm[r]
        Rm[r] = [x / Rm[r][cidx] for x in Rm[r]]
        for i in range(len(Rm)):
            if i != r and Rm[i][cidx] != 0:
                Rm[i] = [a2 - Rm[i][cidx] * b2 for a2, b2 in zip(Rm[i], Rm[r], strict=True)]
        piv.append(cidx)
        r += 1
    free = [cc for cc in range(m) if cc not in piv]
    if len(free) != 1:
        return {"ok": False, "free": len(free)}
    v = [F(0)] * m
    v[free[0]] = F(1)
    for i, cc in enumerate(piv):
        v[cc] = -Rm[i][free[0]]
    from math import gcd, lcm  # noqa: PLC0415

    den = 1
    for x in v:
        den = lcm(den, x.denominator)
    iv = [int(x * den) for x in v]
    g = 0
    for x in iv:
        g = gcd(g, x)
    iv = [x // g for x in iv]
    S = [[0] * n for _ in range(n)]
    for (u, w), x in zip(idx, iv, strict=True):
        S[u][w] = S[w][u] = x
    d = _det([[F(x) for x in r2] for r2 in S])
    return {"ok": True, "form": S, "det": int(d), "det_primes": sorted(LI_primes(int(d)))}


def LI_primes(n: int) -> set[int]:
    out, d, n = set(), 2, abs(n)
    while d * d <= n:
        while n % d == 0:
            out.add(d)
            n //= d
        d += 1
    if n > 1:
        out.add(n)
    return out


__all__ = ["bh_lattice", "companion", "invariant_form", "models", "shape"]
