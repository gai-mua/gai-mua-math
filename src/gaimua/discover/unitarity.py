"""Satake unitarity (E37, plan v11): why tempered Satake parameters make basic-locus intersection matrices definite.

Three mechanisms, checked on data:
1. **Quaternionic (all even g).**
   - The geometric Gram matrix `(−1)^{g/2} G(δ = −2, T)` at `T = 2 cos θ` is **exactly** the Hermitian Gram matrix
     of explicit vectors `v_a ∈ (ℂ²)^{⊗g}` (`realization_check`):
     - each arc `(s → e)` of the link state `a` carries the singlet `e₀ ⊗ e₁ − e₁ ⊗ e₀`;
     - an arc that crosses the seam of the cylinder has its endpoint at `e` twisted by
       `U = diag(e^{iθ}, e^{−iθ})`, a point of the compact torus of `SU(2)`.
   - The singlet is orientation-sensitive: a reversed arc contributes `U^{−1}`. So a loop contributes
     `−tr U^{w}` with `w` its winding number: `−2` if it is contractible, `−2 cos θ` otherwise. The total sign is
     `(−1)^{#loops}`, and its parity is `g/2`, which gives the factor `(−1)^{g/2}`.
   - Hence `(−1)^{g/2} G(−2, 2 cos θ)` is positive semidefinite for every real `θ`. It is definite when
     `det ≠ 0`, i.e. `T² ≠ 4` (Tian–Xiao Thm 3.5, after Martin–Saleur).
   - This is the general-g proof of T2-A-58: **the vectors live in `V_μ = std^{⊗g}` of the dual group `SL₂^g`, and
     the twist is the Satake parameter in the compact form.** It is the mechanism of the principle.
   - `sign_congruence` also records that `δ = −2` and `δ = +2` are congruent by diagonal signs.
2. **Unitary `U(1, 2r)`.** The operator is a scalar `p^{r(r+1)} ∏ (y_i − 2)`. Its sign `(−1)^r` holds on the compact
   torus (`satake.unitary_checks`).
3. **Orthogonal `PSO(2, 2m)`, non-split at `p`.**
   - The 2 × 2 matrix of Xiao–Zhu Lemma 9.4.2 has eigenvalues `c ∏_j (2 + y_j)` and `c ∏_j (2 − y_j)`
     (`so_eigen`). Both have the sign of `c` on the compact torus.
   - At the trivial representation they have the signs `c` and `(−1)^{m−1} c`. The lifted classes there have the
     signature of the middle cohomology of the quadric `Q^{2m−2}`: `(2, 0)` for `m − 1` even and `(1, 1)` for
     `m − 1` odd.
   - For `m = 3` this calibrates `c > 0`.
"""

from __future__ import annotations

import cmath
from fractions import Fraction as F
from itertools import combinations, product
from math import cos, pi
from random import Random
from typing import Any

from gaimua.discover import tlgram as TL


def _vec(state: tuple[tuple[int, int], ...], g: int, theta: float, where: str = "end") -> list[complex]:
    """`v_a` in `(ℂ²)^{⊗g}` as a list of `2^g` coefficients (index bit `i` = the basis vector at node `i`)."""
    out = [0j] * (1 << g)
    U = (cmath.exp(1j * theta), cmath.exp(-1j * theta))
    for ks in product((0, 1), repeat=len(state)):
        idx = 0
        coef = 1 + 0j
        for (s, ln), k in zip(state, ks, strict=True):
            e = (s + ln) % g
            idx |= k << s  # singlet: k at s, 1 − k at e, sign (−1)^k
            idx |= (1 - k) << e
            coef *= (-1) ** k
            if s + ln >= g:  # the arc crosses the seam between node g − 1 and node 0
                coef *= U[1 - k]
        out[idx] += coef
    return out


def realization_check(g: int, theta: float) -> dict[str, Any]:
    S = TL.states(g)
    V = [_vec(a, g, theta) for a in S]
    T = 2 * cos(theta)
    err = 0.0
    for i, a in enumerate(S):
        for j, b in enumerate(S):
            gram = sum((x.conjugate() * y for x, y in zip(V[i], V[j], strict=True)), 0j)
            m0, mT = TL.loops(a, b, g)
            err = max(err, abs(gram - (-1) ** (g // 2) * ((-2) ** m0) * (T**mT)))
    return {"g": g, "theta": theta, "states": len(S), "max_error": err, "ok": err < 1e-9}


def sign_congruence(g: int, T: F) -> dict[str, Any]:
    """Is `(−1)^{g/2} G(−2, T) = D G(2, εT) D` for a sign vector `D` and `ε = ±1`?"""
    S = TL.states(g)
    n = len(S)
    Gm = TL.gram(g, T, -2)
    out = {}
    for eps in (1, -1):
        Gp = TL.gram(g, eps * T, 2)
        R = [[(F(-1) ** (g // 2)) * Gm[i][j] / Gp[i][j] if Gp[i][j] != 0 else None for j in range(n)] for i in range(n)]
        ok = all(R[i][j] in (1, -1) for i in range(n) for j in range(n) if R[i][j] is not None)
        cob = ok and all(
            R[i][j] * R[j][k] * R[k][i] == 1  # pyright: ignore[reportOperatorIssue]
            for i, j, k in combinations(range(n), 3)
            if None not in (R[i][j], R[j][k], R[k][i])
        )
        diag = ok and all(R[i][i] == 1 for i in range(n))
        out[eps] = bool(ok and cob and diag)
    return {"g": g, "eps_plus": out[1], "eps_minus": out[-1], "ok": out[1] or out[-1]}


def so_matrix(m: int, ys: list[F]) -> tuple[F, F]:
    """`(M₊₊, M₊₋)` of Xiao–Zhu Lemma 9.4.2: `Σ_{i even} 2^{m−1−i} S_i`, `Σ_{i odd} 2^{m−1−i} S_i`."""
    from gaimua.discover.satake import esym  # noqa: PLC0415

    a = sum((F(2) ** (m - 1 - i) * esym(ys, i) for i in range(0, m, 2)), F(0))
    b = sum((F(2) ** (m - 1 - i) * esym(ys, i) for i in range(1, m, 2)), F(0))
    return a, b


def so_eigen(m: int, ys: list[F]) -> bool:
    a, b = so_matrix(m, ys)
    pp = pm = F(1)
    for y in ys:
        pp *= 2 + y
        pm *= 2 - y
    disc = F(1)
    for y in ys:
        disc *= 4 - y * y
    return a + b == pp and a - b == pm and a * a - b * b == disc


def checks(seed: int = 74) -> dict[str, Any]:
    rng = Random(seed)
    real = [realization_check(g, th) for g in (2, 4, 6, 8) for th in (0.3, 1.1, 2.0, pi / 3)]
    cong = [sign_congruence(g, T) for g in (2, 4, 6, 8) for T in (F(1, 3), F(-7, 5), F(3, 2))]
    so = []
    for m in (2, 3, 4, 5, 6):
        for _ in range(20):
            ys = [F(rng.randint(-60, 60), rng.randint(1, 9)) for _ in range(m - 1)]
            so.append(so_eigen(m, ys))
    # tempered positivity and the trivial-side signs for m = 3
    temp = all(
        min(sum(so_matrix(3, ys)), so_matrix(3, ys)[0] - so_matrix(3, ys)[1]) > 0
        for ys in ([F(rng.randint(-199, 199), 100) for _ in range(2)] for _ in range(50))
    )
    triv = []
    for p in (3, 5, 7):
        ys = [F(p) ** k + F(1, p) ** k for k in (1, 2)]  # weights of ρ: y = p^{k} + p^{−k}
        a, b = so_matrix(3, ys)
        triv.append((a + b > 0, a - b > 0))
    return {
        "realization": real,
        "sign_congruence": cong,
        "so_eigen": (sum(so), len(so)),
        "so24_tempered_definite": temp,
        "so24_trivial_both_positive": triv,
        "all": (
            all(r["ok"] for r in real)
            and all(c["ok"] for c in cong)
            and all(so)
            and temp
            and all(x == (True, True) for x in triv)
        ),
    }


__all__ = ["checks", "realization_check", "sign_congruence", "so_eigen", "so_matrix"]
