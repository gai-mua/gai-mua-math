"""The world inventor (plan v14 cycle 2): world hypotheses generated from the genome and tested on data (D73).

Before this module, each world-genome operator only predicted what admitting a pack would change. Here every operator
also **turns an obstruction into a world hypothesis with a data prediction**, and the data decides. The core is
engine-general: `Hypothesis` and `invent`. The testers below belong to the domain library of hypergeometric
families; any profile with a parameter family and Frobenius data reuses them.

Operator → hypothesis (applied to the wall points of a family):
* **G7 lift** — the wall points are reductions of a global special member t₀ ∈ ℚ, whose Hodge classes give the Tate
  classes. Prediction: t₀ mod p is a wall point at every good prime.
* **G3 symmetry** — the wall set is stable under an involution of the parameter line preserving the singular set
  {0, 1, ∞}, which would act as an automorphism of the family.
* **G6 stratification** — the wall points lie on a codimension-1 stratum of the family. This is the Newton stratum
  where the middle Hodge slopes (1, 2, 3) merge into an isoclinic slope-2 part. Predictions:
  1. every wall point has a quartic Newton polygon with a slope-2 segment of length 2;
  2. the number of wall points per prime is O(1) (a codimension-1 condition on a curve);
  3. a Newton-jump point is a wall point exactly when its slope-2 factor is rational: by Kronecker, its roots are
     then roots of unity.
* **G10 CM** — the non-Tate part W at the wall points comes from one global CM form. Prediction: one quadratic field
  Q(√(c² − 4)) for all wall points.

`invent` returns the surviving hypotheses with their evidence. The survivors become worlds: an atlas entry and a
generated catalogue pack.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from math import gcd
from typing import Any, Callable

from gaimua.discover import seeds as SE
from gaimua.discover import vocab as V


@dataclass
class Hypothesis:
    operator: str
    name: str
    test: Callable[[list[dict[str, Any]]], dict[str, Any]]


def _sqf(x: F) -> int:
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


def walls(rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
    return [r for r in rows if r.get("ok") and r["m"] >= 3]


def h_lift(rows: list[dict[str, Any]], H: int = 40) -> dict[str, Any]:
    wall = {(r["p"], r["t"]) for r in walls(rows)}
    primes = sorted({r["p"] for r in rows})
    best = []
    for a in range(-H, H + 1):
        for b in range(1, H + 1):
            if gcd(a, b) != 1 or a == 0 or a == b:
                continue
            good = [p for p in primes if a % p and b % p and (a - b) % p]
            if len(good) < 4:
                continue
            hits = sum(1 for p in good if (p, a * pow(b, -1, p) % p) in wall)
            best.append((hits / len(good), hits, len(good), f"{a}/{b}"))
    best.sort(reverse=True)
    top = best[0] if best else None
    return {
        "survives": bool(top and top[0] == 1.0),
        "best": best[:5],
        "verdict": "no global special point of height ≤ %d explains the wall points" % H
        if not (top and top[0] == 1.0)
        else "a global special point explains them",
    }


def moebius() -> dict[str, Any]:
    return {k: (lambda t, p, m=tuple(v): V.apply_mobius(m, t, p)) for k, v in SE.load("inventor-moebius").items()}


def h_symmetry(rows: list[dict[str, Any]]) -> dict[str, Any]:
    wall = {(r["p"], r["t"]) for r in walls(rows)}
    res = {}
    for name, f in moebius().items():
        img = [((p, f(t, p)) in wall) for p, t in wall if f(t, p) not in (0, 1, None)]
        res[name] = round(sum(img) / len(img), 3) if img else None
    return {"survives": any(v == 1.0 for v in res.values() if v is not None), "closure": res}


def _is_square(x: F) -> bool:
    if x < 0:
        return False
    from math import isqrt  # noqa: PLC0415

    n, d = x.numerator, x.denominator
    return isqrt(n) ** 2 == n and isqrt(d) ** 2 == d


def rational_split(r: dict[str, Any]) -> bool:
    """`u⁴ − a u³ + b u² − a u + 1 = (u² + c u + 1)(u² + d u + 1)` over ℚ ⇔ `a² − 4(b − 2)` is a rational square."""
    a, b = F(r["a"]), F(r["b"])
    return _is_square(a * a - 4 * (b - 2))


def h_newton(rows: list[dict[str, Any]]) -> dict[str, Any]:
    ok = [r for r in rows if r.get("ok")]
    wl = walls(rows)
    jumped = lambda r: sum(1 for s in r["newton_quartic"] if s == 2.0) >= 2  # noqa: E731
    all_wall_jump = all(jumped(r) for r in wl)
    jump_pts = [r for r in ok if jumped(r)]
    jump_not_wall = [r for r in jump_pts if r["m"] < 3]
    per_p: dict[int, int] = {}
    for r in wl:
        per_p[r["p"]] = per_p.get(r["p"], 0) + 1
    primes = sorted({r["p"] for r in ok})
    counts = [per_p.get(p, 0) for p in primes]
    mean = sum(counts) / len(counts)
    # O(1) per prime: no growth with p (compare the first and the second half)
    h = len(primes) // 2
    first, second = sum(counts[:h]) / h, sum(counts[h:]) / (len(primes) - h)
    strata = {}
    for r in wl:
        strata[str(r["newton_quartic"])] = strata.get(str(r["newton_quartic"]), 0) + 1
    kron = all((r["m"] >= 3) == rational_split(r) for r in jump_pts)
    return {
        "survives": all_wall_jump and second < 3 * max(first, 0.5) and kron,
        "kronecker_law": kron,
        "kronecker_counts": {
            "jump_and_split": sum(1 for r in jump_pts if rational_split(r)),
            "jump_and_wall": sum(1 for r in jump_pts if r["m"] >= 3),
        },
        "every_wall_point_newton_jumped": all_wall_jump,
        "newton_jump_points": len(jump_pts),
        "jump_but_not_wall": [(r["p"], r["t"], r["newton_quartic"]) for r in jump_not_wall],
        "walls_per_prime": dict(zip(primes, counts, strict=True)),
        "mean_per_prime": round(mean, 3),
        "first_half_mean": round(first, 3),
        "second_half_mean": round(second, 3),
        "strata": strata,
    }


def h_cm(rows: list[dict[str, Any]]) -> dict[str, Any]:
    fields = {}
    for r in walls(rows):
        c = F(r["non_tate"][1]) if len(r["non_tate"]) == 3 else None
        if c is None:
            continue
        fields.setdefault(_sqf(c * c - 4), []).append((r["p"], r["t"]))
    return {"survives": len(fields) == 1, "fields": {str(k): v for k, v in fields.items()}}


def hypotheses() -> list[Hypothesis]:
    return [Hypothesis(h["operator"], h["name"], globals()[h["test"]]) for h in SE.load("inventor-hypotheses")]


def invent(rows: list[dict[str, Any]]) -> dict[str, Any]:
    res = []
    for h in hypotheses():
        r = h.test(rows)
        res.append({"operator": h.operator, "hypothesis": h.name, "survives": r["survives"], "evidence": r})
    surv = [x for x in res if x["survives"]]
    return {
        "tested": len(res),
        "survivors": [x["hypothesis"] for x in surv],
        "results": res,
        "world": next(
            (
                SE.load("inventor-world-text").get(x["operator"])
                for x in surv
                if x["operator"] in SE.load("inventor-world-text")
            ),
            None,
        ),
    }


__all__ = ["Hypothesis", "h_cm", "h_lift", "h_newton", "h_symmetry", "hypotheses", "invent", "walls"]
