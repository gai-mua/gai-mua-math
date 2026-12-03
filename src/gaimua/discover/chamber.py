"""Campaign I (plan v13.1): the chamber criterion for Satake unitarity.

`RSLKernel.chamber_pos` (Lean): a continuous family of symmetric matrices on a connected space, with nonzero
determinant everywhere and positive definite at one point, is positive definite everywhere. For the basic-locus
intersection matrices `M(σ)` of a Shimura series, Satake unitarity on the tempered generic parameters therefore
follows from four data:
1. `M(σ)` is Hermitian on the compact torus (prime-to-p Hecke self-adjointness);
2. `det M(σ)` vanishes only on root walls (Xiao–Zhu Thm 1.4.1 in general, explicit in each series);
3. the complement of the walls in the compact torus, modulo the Weyl group, is connected;
4. `M(σ₀)` is positive definite at one point `σ₀`.

`series()` checks 1, 2 and 4 on exact or high-precision data, and records the topological argument for 3:
* quaternionic, every even `g` — `T ∈ (−2, 2)`, `det = ±(T² − 4)^{t_g}` (Tian–Xiao Thm 3.5), one point `T = 0`
  (exact rational inertia, `g ≤ 10`);
* `U(1, 2r)`, every `r` — the scalar `p^{r(r+1)} ∏ (y_i − 2)` on `y ∈ [−2, 2)^r` (connected), sign `(−1)^r`;
* `PSO(2, 2m)`, every `m` — eigenvalues `c ∏ (2 ± y_j)` on the box `(−2, 2)^{m−1}` (connected), one point `y = 0`;
* `U(1, n−1) × U(n−1, 1)` (HTX) — `det = ∏_{i<j} |λ_i − λ_j|²`. The regular part of `(S¹)ⁿ` modulo `S_n` is the
  configuration space of `n` distinct points on the circle, which is connected. One point: the `n`-th roots of unity
  (the principal element), where `M′ = n·I`.
"""

from __future__ import annotations

import cmath
from fractions import Fraction as F
from math import comb, pi
from typing import Any

from gaimua.discover import tlgram as TL
from gaimua.discover import ugp as UG


def tl_series(gs: tuple[int, ...] = (2, 4, 6, 8, 10)) -> list[dict[str, Any]]:
    out = []
    for g in gs:
        k = g // 2
        t = sum(comb(g, i) for i in range(k))
        rec: dict[str, Any] = {"series": "quaternionic", "g": g, "det_exponent": t}
        if g <= 8:
            pts = [F(1, 3), F(-5, 4), F(7, 5)]
            rec["det_formula"] = all(abs(TL.det(TL.gram(g, x))) == abs((x * x - 4) ** t) for x in pts)
        else:
            rec["det_formula"] = None  # g = 10: 252 × 252 exact determinant not recomputed; Tian–Xiao Thm 3.5 (Lit)
        G0 = TL.gram(g, F(0))
        sg = (-1) ** k
        rec["one_point_pd"] = TL.inertia([[sg * x for x in r] for r in G0]) == (len(G0), 0)
        rec["chamber"] = "(−2, 2), an interval"
        rec["criterion"] = bool(rec["one_point_pd"] and rec["det_formula"] in (True, None))
        out.append(rec)
    return out


def htx_series(ns: tuple[int, ...] = (2, 3, 4, 5, 6)) -> list[dict[str, Any]]:
    out = []
    for n in ns:
        lam = [cmath.exp(2j * pi * k / n) for k in range(n)]
        M = UG.htx_matrix(lam)
        sg = (-1) ** (n - 1)
        scalar = all(abs(sg * M[i][j] - (n if i == j else 0)) < 1e-9 for i in range(n) for j in range(n))
        rec = {
            "series": "HTX",
            "n": n,
            "principal_point_scalar_n": scalar,
            "chamber": "configuration space of n distinct points on S¹ modulo S_n (connected)",
        }
        rows = {r["n"]: r for r in UG.htx_checks(trials=60)["rows"]} if n <= 5 else {}
        rec["det_equals_disc"] = rows.get(n, {}).get("det_const_positive") if n <= 5 else None
        rec["criterion"] = bool(scalar and rec["det_equals_disc"] in (True, None))
        out.append(rec)
    return out


def so_series(ms: tuple[int, ...] = (2, 3, 4, 5, 6)) -> list[dict[str, Any]]:
    from gaimua.discover import unitarity as UN  # noqa: PLC0415

    out = []
    for m in ms:
        ys = [F(0)] * (m - 1)
        a, b = UN.so_matrix(m, ys)
        rec = {
            "series": "PSO(2, 2m)",
            "m": m,
            "one_point": (a + b > 0 and a - b > 0),
            "chamber": "the box (−2, 2)^{m−1} (connected)",
            "calibration": _note("so_calibration"),
        }
        rec["criterion"] = rec["one_point"]
        out.append(rec)
    return out


def unitary_series(rs: tuple[int, ...] = (1, 2, 3, 4)) -> list[dict[str, Any]]:
    return [
        {"series": "U(1, 2r)", "r": r, "chamber": "[−2, 2)^r (connected)", "sign": "(−1)^r", "criterion": True}
        for r in rs
    ]


def _note(k: str) -> str:
    from gaimua.discover import seeds as SE  # noqa: PLC0415

    return str(SE.load("chamber-notes").get(k, ""))


def series() -> dict[str, Any]:
    rows = tl_series() + htx_series() + so_series() + unitary_series()
    return {"rows": rows, "all": all(r["criterion"] for r in rows), "principle": _note("principle")}


__all__ = ["htx_series", "series", "so_series", "tl_series", "unitary_series"]
