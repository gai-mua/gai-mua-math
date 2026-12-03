"""Wall points: ordinarity, the Newton–Hodge decomposition, and the search for CM lifts (plan v19.1 U4, D82).
Engine-general for the weight-w hypergeometric worlds; the data are the family rows of `tools/m5_hgmfam.py`.

At a wall point (p, t) the Frobenius polynomial of the rank-5 piece is (Tate part, slope w/2, rank m) × (non-Tate
quadratic x² − a x + p^w). This module reads off:

* the Newton polygon of the piece and its Hodge polygon (Hodge numbers 1, …, 1), the break points where they touch,
  and the pieces of Katz's Newton–Hodge decomposition (an F-crystal filtration whenever a break point of the Newton
  polygon lies on the Hodge polygon);
* height one (a unit root: p ∤ a) — the hypothesis under which canonical lifts are expected; whether the cited
  theorems' hypotheses hold is a question for the literature card, not decided here;
* `cm_search`: rational parameters t₀ of small height whose reductions are walls at a positive proportion of primes.
  If the motive at t₀ had complex multiplication, its Frobenius at a positive density of primes would have a large
  Tate part; for big monodromy this has density zero. A t₀ with a high wall rate is a CM candidate, and a wall point
  (p, t) with t ≡ t₀ is a candidate for a CM lift. The statistic is evidence, not a proof of CM.
"""

from __future__ import annotations

from fractions import Fraction as F
from typing import Any


def vp(n: int, p: int) -> int:
    if n == 0:
        return 10**9
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def newton_hodge(p: int, w: int, m: int, a_norm: F) -> dict[str, Any]:
    """Rank m + 2 piece: Tate part of rank m (slope w/2), non-Tate x² − a x + p^w with a = a_norm · p^{w/2}."""
    a = a_norm * p ** (w // 2)
    if a.denominator != 1:
        return {"error": "trace not integral", "a": str(a)}
    a = int(a)
    v = vp(a, p)
    s = (float(min(v, w / 2)), float(w - min(v, w / 2)))
    slopes = sorted([w / 2] * m + list(s))
    n = m + 2
    hodge = list(range(n)) if n == w + 1 else None
    NP, HP = [0.0], [0.0]
    for x in slopes:
        NP.append(NP[-1] + x)
    if hodge is not None:
        for x in hodge:
            HP.append(HP[-1] + x)
    touch = [i for i in range(n + 1) if hodge is not None and abs(NP[i] - HP[i]) < 1e-9]
    breaks = [i for i in range(1, n) if abs((NP[i] - NP[i - 1]) - (NP[i + 1] - NP[i])) > 1e-9]
    pieces = []
    cuts = [0] + [i for i in breaks if i in touch] + [n]
    for lo, hi in zip(cuts, cuts[1:], strict=False):
        pieces.append({"rank": hi - lo, "slopes": slopes[lo:hi], "hodge": (hodge[lo:hi] if hodge else None)})
    return {
        "a": a,
        "unit_root": v == 0,
        "slopes": slopes,
        "ordinary": hodge is not None and NP == HP,
        "touching_breaks": [i for i in breaks if i in touch],
        "pieces": pieces,
    }


def wall_report(rows: list[dict[str, Any]], w: int = 4) -> list[dict[str, Any]]:
    out = []
    for r in rows:
        if not r.get("ok") or r.get("m", 0) < 3 or len(r.get("non_tate", [])) != 3:
            continue
        a_norm = F(r["non_tate"][1]) * -1
        nh = newton_hodge(r["p"], w, r["m"], a_norm)
        out.append({"p": r["p"], "t": r["t"], "m": r["m"], **nh})
    return out


def cm_search(
    alpha: list[F],
    primes: list[int],
    height: int = 30,
    min_primes: int = 8,
    rate: float = 0.25,
    hyper: Any = None,
    analyse: Any = None,
) -> dict[str, Any]:
    """Wall rates of rational t₀ = a/b, |a|, |b| ≤ height, over the primes (p ≡ 1 mod the denominators)."""
    tab: dict[int, dict[int, int]] = {}
    for p in primes:
        per = {r: hyper(p, r, alpha) for r in (1, 2)}
        tab[p] = {}
        for t in range(2, p):
            rec = analyse(p, t, {r: per[r][t] for r in per})
            if rec.get("ok"):
                ms = [rec["m"]] if rec.get("eps") is not None else [c["m"] for c in rec.get("candidates", [])]
                tab[p][t] = max(ms) if ms else 0
    base = sum(1 for p in tab for t in tab[p] if tab[p][t] >= 3) / max(1, sum(len(v) for v in tab.values()))
    seen: set[F] = set()
    cands = []
    for b in range(1, height + 1):
        for a in range(-height, height + 1):
            if a == 0:
                continue
            t0 = F(a, b)
            if t0 in seen or t0 == 1:
                continue
            seen.add(t0)
            hits, n = [], 0
            for p in primes:
                if t0.denominator % p == 0 or t0.numerator % p == 0 or (t0.numerator - t0.denominator) % p == 0:
                    continue
                t = t0.numerator * pow(t0.denominator, -1, p) % p
                if t in tab[p]:
                    n += 1
                    if tab[p][t] >= 3:
                        hits.append(p)
            if n >= min_primes and len(hits) / n >= rate:
                cands.append({"t0": str(t0), "primes": n, "wall_primes": hits, "rate": round(len(hits) / n, 3)})
    cands.sort(key=lambda c: -c["rate"])
    return {
        "primes": primes,
        "height": height,
        "values_tested": len(seen),
        "background_wall_rate": round(base, 4),
        "candidates": cands[:20],
        "threshold": rate,
    }


def lift_candidates(walls: list[dict[str, Any]], cm: dict[str, Any]) -> list[dict[str, Any]]:
    out = []
    for w in walls:
        hit = []
        for c in cm["candidates"]:
            t0 = F(c["t0"])
            p = w["p"]
            if t0.denominator % p and t0.numerator * pow(t0.denominator, -1, p) % p == w["t"]:
                hit.append(c["t0"])
        out.append({"p": w["p"], "t": w["t"], "cm_candidates_reducing_here": hit})
    return out


__all__ = ["cm_search", "lift_candidates", "newton_hodge", "wall_report"]
