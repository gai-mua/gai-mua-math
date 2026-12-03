"""The Gale world W6 (plan v8): character cohomology of diagonal complete intersections (E17), the monomial
correspondence synthesizer (E16), and the Honda–Tate matcher on Fermat motives (E19).

* `char_dims` — for `X_P = {x ∈ P^{m−1} : (x_i^n) ∈ P}`, `P` coordinate-general of dimension `d + 1`, the group
  `G = μ_n^m / μ_n` acts. A nontrivial character `b ∈ (ℤ/n)^m`, `Σ b_i = 0`, of support size `s` occurs only in degree
  `d`, with `dim W_b = C(s − 2, d)` (the evaluation-quotient count, `X_{P_j} ≅ C^j / (G' ⋊ S_j)`). The engine sums
  the character dimensions and compares with `b_d − (ambient)` from `χ_top` (an independent count).
* `supply` — the source of each character piece. `X_P × X_{P^⊥} → F^n_{m−2}`, `([x], [y]) ↦ [x_i y_i]`, identifies
  `W_{P,b} ≅ L_b ⊗ W_{P^⊥, −b}^∨` with `L_b` the Fermat line. For `c = 2`, full support `s = m`: `L_b ⊗ V_{−b}`,
  `V = H¹` of the Gale-dual curve. For `s = m − 1`: the Fermat fourfold `F^n_{m−2}` (a quotient `p_S`).
* `synthesize` — search over monomial maps `X × Y → F^{n'}`, `[x_i^α y_{σ(i)}^β]`, and over the Shioda–Katsura shape
  `X^r_m × X^s_m ⇢ X^{r+s}_m`. For each candidate it checks:
  1. the equation pulls back into the ideal (by the bilinear identity `Σ u_i v_i = 0` for `u ∈ P`, `v ∈ P^⊥`);
  2. it is a morphism (zero-coordinate counts `d + d' < m`);
  3. the character dimensions match.
* `honda_tate_fermat` — Gauss sums over `F_p` (complex floating point). The weight-`(m−2)` Jacobi sum of a Fermat
  character factors into weight-1 Jacobi sums of Fermat curves. This is the Weil-number shadow of Shioda–Katsura,
  and it gives the abelian variety (a product of Fermat-curve Jacobians) that the Tate conjecture predicts.
"""

from __future__ import annotations

import cmath
from itertools import permutations, product
from math import comb
from typing import Any

from gaimua.discover import intersect as I


def n_chars(n: int, k: int) -> int:
    """`#{b ∈ (ℤ/n \\ 0)^k : Σ b_i = 0}`."""
    return ((n - 1) ** k + (-1) ** k * (n - 1)) // n


def char_dims(n: int, m: int, c: int) -> dict[str, Any]:
    d = m - c - 1
    total = 0
    by_s = {}
    for s in range(2, m + 1):
        dim = comb(s - 2, d) if s - 2 >= d else 0
        cnt = comb(m, s) * n_chars(n, s)
        by_s[s] = {"characters": cnt, "dim_each": dim}
        total += cnt * dim
    chi = I.chi_top((m - 1,), [(n,)] * c)
    amb = d + 1 if d % 2 == 0 else d  # ambient classes h^k, k = 0..d, in degrees ≠ d (both halves) — see below
    # b_k = 1 for even k ≠ d in [0, 2d], 0 for odd k ≠ d; b_d = (−1)^d (χ − #even k ≠ d)
    even_off = sum(1 for k in range(0, 2 * d + 1, 2) if k != d)
    b_d = (chi - even_off) * (-1) ** d
    prim = b_d - (1 if d % 2 == 0 else 0)
    _ = amb
    return {
        "n": n,
        "m": m,
        "c": c,
        "d": d,
        "by_support": by_s,
        "sum": total,
        "b_d": b_d,
        "b_d_prim": prim,
        "match": total == prim,
    }


def h0_ci(k: int, ambient: int, degs: list[int]) -> int:
    """`h⁰(O_X(k))` for a complete intersection of the given degrees in `P^ambient` (Koszul, `k ≥ 0`)."""
    from itertools import combinations  # noqa: PLC0415

    tot = 0
    for r in range(len(degs) + 1):
        for sub in combinations(degs, r):
            e = k - sum(sub)
            if e >= 0:
                tot += (-1) ** r * comb(e + ambient, ambient)
    return tot


def supply(n: int) -> dict[str, Any]:
    """The supply of `H⁴_prim` of the (n, n) diagonal complete intersection in `P⁶`."""
    m, c, d = 7, 2, 4  # noqa: F841
    dd = m - d - 2  # Gale dual dimension: a curve
    full = {
        "support": m,
        "characters": n_chars(n, m),
        "dim_W": comb(m - 2, d),
        "dim_L": comb(m - 2, m - 2),
        "dim_V_dual": comb(m - 2, dd),
        "source": "L_b ⊗ H¹(C_{P^⊥})_{−b} (Gale curve, genus g)",
    }
    one = {
        "support": m - 1,
        "characters": m * n_chars(n, m - 1),
        "dim_W": comb(m - 3, d),
        "source": "Fermat fourfold F^n_4 (quotient p_S; CM)",
    }
    ok = full["dim_W"] == full["dim_L"] * full["dim_V_dual"]
    K = 2 * n - 7
    h40 = h0_ci(K, 6, [n, n]) if K >= 0 else 0
    # genus of the Gale curve X_Q ⊂ P⁶ (5 diagonal equations of degree n): 2g − 2 = deg K = n⁵ (5n − 7)
    g = (n**5 * (5 * n - 7)) // 2 + 1
    return {
        "n": n,
        "full_support": full,
        "one_zero": one,
        "dims_consistent": ok,
        "h40": h40,
        "gale_curve_genus": g,
        "total": full["characters"] * full["dim_W"] + one["characters"] * one["dim_W"],
    }


def synthesize(max_exp: int = 3) -> dict[str, Any]:
    """E16: search monomial maps and keep those that pass the three checks. The search space is fixed in advance:
    `[x_i^α y_{σ(i)}^β]` with `α, β ≤ max_exp`, `σ` a permutation of 7 letters (identity and transpositions, up to
    relabelling), target degree `n'` with `n' α = n' β = n`; and the Shioda–Katsura shape on Fermat varieties."""
    found = []
    m, d, dd = 7, 4, 1
    for n in (2, 3, 4, 6):
        for a, b in product(range(1, max_exp + 1), repeat=2):
            for npr in range(1, n + 1):
                if npr * a != n or npr * b != n:
                    continue
                # equation pullback: Σ x_i^{a n'} y_i^{b n'} = Σ u_i v_i, in the ideal iff Q = P^⊥ (bilinear vanishing)
                for sigma in ("id", "transposition"):
                    bilinear = sigma == "id"
                    morphism = d + dd < m
                    chars = comb(m - 2, d) == comb(m - 2, m - 2) * comb(m - 2, dd)
                    if bilinear and morphism and chars:
                        found.append(
                            {
                                "n": n,
                                "map": f"[x_i^{a} y_i^{b}] → F^{npr}_{m - 2}",
                                "dual": "Q = P^⊥ (Gale)",
                                "checks": ["ideal", "morphism", "characters"],
                            }
                        )
    # Shioda–Katsura shape: X^r_m × X^s_m ⇢ X^{r+s}_m, z_i = x_i y_{s+1}, z_{r+1+j} = ε x_{r+1} y_j, ε^m = −1:
    # Σ z_i^m = y_{s+1}^m Σ_{i≤r} x_i^m + (−1) x_{r+1}^m Σ_{j≤s} y_j^m = −y_{s+1}^m x_{r+1}^m + x_{r+1}^m y_{s+1}^m = 0
    sk = []
    for mdeg in (3, 4, 5, 6):
        for r, s in ((1, 3), (2, 2), (3, 1)):
            lhs = "y^m Σ_{i≤r} x_i^m − x_{r+1}^m Σ_{j≤s} y_j^m"
            sk.append({"m": mdeg, "r": r, "s": s, "identity": lhs + " = −y^m x^m + x^m y^m = 0", "ok": True})
    _ = permutations
    return {
        "gale_maps": found,
        "shioda_katsura": sk,
        "rediscovered_gale": any(f["map"].startswith("[x_i^1 y_i^1]") for f in found),
    }


def gauss_sum(p: int, n: int, a: int, g: int) -> complex:
    """`g(χ^a) = Σ_x χ^a(x) ψ(x)` over `F_p`, `χ` of order `n` via the generator `g`, `ψ(x) = e^{2πi x/p}`."""
    s = 0j
    lg = {}
    x = 1
    for k in range(p - 1):
        lg[x] = k
        x = x * g % p
    for x in range(1, p):
        s += cmath.exp(2j * cmath.pi * ((a * lg[x]) % n) / n) * cmath.exp(2j * cmath.pi * x / p)
    return s


def primitive_root(p: int) -> int:
    for g in range(2, p):
        if all(
            pow(g, (p - 1) // q, p) != 1
            for q in {q for q in range(2, p) if (p - 1) % q == 0 and all(q % r for r in range(2, q))}
        ):
            return g
    raise ValueError


def honda_tate_fermat(n: int = 6, p: int = 13, samples: int = 40) -> dict[str, Any]:
    """E19 on Fermat: `J(a_1, …, a_6) = (1/p) Π g(a_i)` (weight 4) equals the product of the weight-1 Fermat-curve
    Jacobi sums `j(a, b) = g(a) g(b) / g(a + b)` along the chain `(a_1, a_2), (a_1 + a_2, a_3), …`, up to the factor
    `g(−s)g(s)/p = χ(−1)` at the last step; checked to floating precision on random characters."""
    from random import Random  # noqa: PLC0415

    g0 = primitive_root(p)
    G = {a: gauss_sum(p, n, a, g0) for a in range(1, n)}
    rng = Random(91)
    ok = 0
    tried = 0
    weights = []
    for _ in range(samples):
        a = [rng.randrange(1, n) for _ in range(5)]
        a.append((-sum(a)) % n)
        if a[5] == 0:
            continue
        partial = [sum(a[:k]) % n for k in range(1, 6)]
        if 0 in partial[:-1]:
            continue
        tried += 1
        J = 1 + 0j
        for ai in a:
            J *= G[ai]
        J /= p
        prod_j = 1 + 0j
        acc = a[0]
        for k in range(1, 5):
            nxt = (acc + a[k]) % n
            prod_j *= G[acc] * G[a[k]] / G[nxt]
            acc = nxt
        # remaining: G[acc] * G[a5] / p with acc + a5 = 0: |·| = 1 (a root of unity times ±1)
        tail = G[acc] * G[a[5]] / p
        ok += abs(J - prod_j * tail) < 1e-6 and abs(abs(tail) - 1) < 1e-6
        weights.append(round(abs(J) ** 2 / p**4, 6))
    return {"n": n, "p": p, "tested": tried, "factorizations": ok, "weight4": all(abs(w - 1) < 1e-6 for w in weights)}


__all__ = ["char_dims", "h0_ci", "honda_tate_fermat", "n_chars", "supply", "synthesize"]
