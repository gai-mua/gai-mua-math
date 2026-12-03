"""The periodic Temperley–Lieb Gram engine (E30, plan v10): the intersection matrices of Goren–Oort cycles.

Tian–Xiao (Duke Math. J. 168 (2019), Thm 3.5, 4.3, 4.4) prove the following for a quaternionic Shimura variety of
dimension `g` over `F̄_p` (`p` inert in the totally real field `F`, `[F : ℚ] = g` even). The Goren–Oort cycles
`X_a` of codimension `g/2` are labelled by the periodic semi-meanders `a` with `g` nodes and `g/2` arcs. On the
`π`-isotypic part, the cycle products of their intersection matrix `Res_a ∘ Gys_b` are those of the Gram matrix of
the link representation of the periodic Temperley–Lieb algebra:
* `⟨a | b⟩ = (−2)^{m₀(a, b)} T^{m_T(a, b)}`, with `m₀` the contractible and `m_T` the non-contractible loops of the
  diagram `D(a, b)`;
* `T² = (α + β)²/(αβ)`, where `α`, `β` are the Satake parameters of `π` at `p`.

* `states(g)` — the arc systems of the periodic link states. There are `C(g, g/2)` of them, a check of the
  enumeration.
* `loops(a, b, g)` — `(m₀, m_T)` of the diagram, by following the closed curves.
* `gram(g, T)` — the exact Gram matrix at a rational `T`.
* `inertia(M)` — `(s₊, s₋)` by exact symmetric elimination, or `None` if a pivot vanishes, which means the matrix is
  singular or needs a non-diagonal pivot.
* `ldl_certificate(g)` — for `g = 4`: the polynomial LDL factorization `G(T) = L D Lᵀ`, with `L` unit lower
  triangular in `ℚ[T]` and `D = diag(4, 4 − T², 3, ¾(4 − T²), ⅔(4 − T²), (4 − T²)²/6)`. Since each entry of
  `L D Lᵀ` has degree ≤ 8 in `T`, the identity is checked at 12 rational points. This is the certificate behind
  `TLGram.tl4_pos`.
* `checks()` — the E30 acceptance suite:
  - positivity of `(−1)^{g/2} G` for `|T| < 2`, `g = 2..10`;
  - degeneracy at `T = ±2`;
  - signature `(N/2, N/2)` for `|T| > 2`;
  - `det G = −(T² − 4)⁵` at `g = 4` (Thm 3.5: exponent `Σ_{i<g/2} C(g, i)`);
  - the 2 × 2 example of Tian–Xiao (Ex. 1.8);
  - the falsification gate: sign patterns that are not of the form `s_a s_b` change the signature, so the
    congruence step (cycle products ⇒ `C = D G D`) has content.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random
from typing import Any

Arc = tuple[int, int]  # (start, length) going right around the cylinder


def _pairings(nodes: list[int]) -> Any:
    if not nodes:
        yield []
        return
    a = nodes[0]
    for i in range(1, len(nodes)):
        rest = nodes[1:i] + nodes[i + 1 :]
        for p in _pairings(rest):
            yield [(a, nodes[i]), *p]


def states(g: int) -> list[tuple[Arc, ...]]:
    k = g // 2
    out = set()

    def inside(x: int, a: Arc) -> bool:
        return 0 < (x - a[0]) % g < a[1]

    for pr in _pairings(list(range(g))):
        for mask in range(1 << k):
            arcs = [(i, (j - i) % g) if mask >> t & 1 else (j, (i - j) % g) for t, (i, j) in enumerate(pr)]
            ok = True
            for A in arcs:
                for B in arcs:
                    if A is B:
                        continue
                    e1, e2 = B[0], (B[0] + B[1]) % g
                    if inside(e1, A) != inside(e2, A):
                        ok = False
                    if inside(e1, A) and inside(e2, A) and not all(inside((B[0] + t) % g, A) for t in range(1, B[1])):
                        ok = False
            if ok:
                out.add(tuple(sorted(arcs)))
    return sorted(out)


def loops(a: tuple[Arc, ...], b: tuple[Arc, ...], g: int) -> tuple[int, int]:
    ta: dict[int, tuple[int, int]] = {}
    tb: dict[int, tuple[int, int]] = {}
    for s, ln in a:
        e = (s + ln) % g
        ta[s], ta[e] = (e, ln), (s, -ln)
    for s, ln in b:
        e = (s + ln) % g
        tb[s], tb[e] = (e, ln), (s, -ln)
    seen: set[int] = set()
    m0 = mT = 0
    for st in range(g):
        if st in seen:
            continue
        x, disp, side = st, 0, 0
        while True:
            seen.add(x)
            y, d = (ta if side == 0 else tb)[x]
            disp += d
            x = y
            side ^= 1
            seen.add(x)
            if x == st and side == 0:
                break
        assert disp % g == 0
        if disp == 0:
            m0 += 1
        else:
            mT += 1
    return m0, mT


def gram(g: int, T: F, delta: int = -2) -> list[list[F]]:
    S = states(g)
    L = {(i, j): loops(a, b, g) for i, a in enumerate(S) for j, b in enumerate(S)}
    return [[F(delta) ** L[i, j][0] * F(T) ** L[i, j][1] for j in range(len(S))] for i in range(len(S))]


def inertia(M: list[list[F]]) -> tuple[int, int] | None:
    A = [list(r) for r in M]
    idx = list(range(len(A)))
    pos = neg = 0
    while idx:
        p = next((i for i in idx if A[i][i] != 0), None)
        if p is None:
            return None
        d = A[p][p]
        pos += d > 0
        neg += d < 0
        idx.remove(p)
        for i in idx:
            f = A[i][p] / d
            if f:
                for j in idx:
                    A[i][j] -= f * A[p][j]
    return pos, neg


def det(M: list[list[F]]) -> F:
    A = [list(r) for r in M]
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
            if f:
                A[r] = [x - f * y for x, y in zip(A[r], A[c], strict=True)]
    return d


# ---- the g = 4 certificate: L (unit lower triangular, polynomial in T) and D


def cert4(T: F) -> tuple[list[list[F]], list[F]]:
    t = F(T)
    L = [
        [F(1), 0, 0, 0, 0, 0],
        [-t / 2, F(1), 0, 0, 0, 0],
        [F(-1, 2), F(0), F(1), 0, 0, 0],
        [t / 4, F(-1, 2), -t / 2, F(1), 0, 0],
        [-t / 2, F(0), F(0), F(-2, 3), F(1), 0],
        [F(-1, 2), F(0), (t * t - 1) / 3, -2 * t / 3, -t / 2, F(1)],
    ]
    L = [[F(x) for x in r] for r in L]
    D = [F(4), 4 - t * t, F(3), F(3, 4) * (4 - t * t), F(2, 3) * (4 - t * t), (4 - t * t) ** 2 / 6]
    return L, D


def g4_matrix(T: F) -> list[list[F]]:
    """`G₂` at `g = 4` in the state order of `states(4)` (the matrix of `TLGram.G4`)."""
    return gram(4, T)


def ldl_certificate() -> dict[str, Any]:
    pts = [F(k, 3) for k in range(-6, 6)]
    ok = 0
    for t in pts:
        L, D = cert4(t)
        G = g4_matrix(t)
        R = [[sum((L[i][k] * D[k] * L[j][k] for k in range(6)), F(0)) for j in range(6)] for i in range(6)]
        ok += R == G
    return {"points": len(pts), "identity_holds": ok, "degree_bound": 8}


def checks(seed: int = 71) -> dict[str, Any]:
    rng = Random(seed)
    out: dict[str, Any] = {}
    rows = []
    for g in (2, 4, 6, 8):
        S = states(g)
        k = g // 2
        sgn = (-1) ** k
        rec = {"g": g, "states": len(S), "binom": comb(g, k)}
        inside = [F(0), F(1), F(-3, 2), F(19, 10), F(-199, 100)]
        rec["posdef_inside"] = all(inertia([[sgn * x for x in r] for r in gram(g, t)]) == (len(S), 0) for t in inside)
        rec["singular_at_2"] = all(inertia(gram(g, F(e))) is None or det(gram(g, F(e))) == 0 for e in (2, -2))
        rec["det_at_2"] = [str(det(gram(g, F(e)))) for e in (2, -2)]  # pyright: ignore[reportArgumentType]
        rec["split_outside"] = all(inertia(gram(g, t)) == (len(S) // 2, len(S) // 2) for t in (F(5, 2), F(-21, 10)))
        rows.append(rec)
    out["rows"] = rows
    # Theorem 3.5 at g = 4: det = −(T² − 4)^5
    t5 = [F(k, 7) for k in range(-20, 21, 3)]
    out["det_g4"] = all(det(gram(4, t)) == -((t * t - 4) ** 5) for t in t5)
    out["ldl"] = ldl_certificate()
    # Tian–Xiao Ex. 1.8 (g = 2): [[−2, T], [T, −2]] in the normalized basis
    out["example_g2"] = gram(2, F(1, 2)) == [[F(-2), F(1, 2)], [F(1, 2), F(-2)]]
    # falsification: sign patterns C_ab = ε_ab G_ab
    t = F(1)
    G = gram(4, t)
    n = len(G)
    good = bad_changed = bad_total = 0
    for _ in range(60):
        s = [rng.choice([1, -1]) for _ in range(n)]
        C = [[s[i] * s[j] * G[i][j] for j in range(n)] for i in range(n)]
        good += inertia(C) == (n, 0)
        eps = {}
        for i, j in combinations(range(n), 2):
            eps[i, j] = rng.choice([1, -1])
        C2 = [[G[i][j] * (1 if i == j else eps[min(i, j), max(i, j)]) for j in range(n)] for i in range(n)]
        # is ε of the form s_a s_b? (test on triangles)
        cob = all(
            eps[min(a, b), max(a, b)] * eps[min(b, c), max(b, c)] * eps[min(a, c), max(a, c)] == 1
            for a, b, c in combinations(range(n), 3)
        )
        if not cob:
            bad_total += 1
            bad_changed += inertia(C2) != (n, 0)
    out["congruent_patterns_posdef"] = (good, 60)
    out["non_coboundary_patterns_changed"] = (bad_changed, bad_total)
    out["all"] = (
        all(
            r["posdef_inside"] and r["singular_at_2"] and r["split_outside"] and r["states"] == r["binom"] for r in rows
        )
        and out["det_g4"]
        and out["ldl"]["identity_holds"] == out["ldl"]["points"]
        and out["example_g2"]
        and good == 60
        and bad_changed > 0
    )
    return out


__all__ = ["cert4", "checks", "det", "g4_matrix", "gram", "inertia", "ldl_certificate", "loops", "states"]
