"""Abduction (E63), Hasse–Witt discovery (E64) and law lifting (E69): plan v15, engine-general core with a
Frobenius-data feature library (D71).

**Abduction.** The input is records (dicts) and a target predicate. The engine generates atomic features from generic
functionals of the records, then searches conjunctions of ≤ 2 atoms:
* **laws** — the conjunction is equivalent to the target on the training part;
* **necessary conditions** — target ⇒ atom, where the atom is rare.
Laws are ranked by length, validated on the held-out part, and only held-out-valid laws are kept. Features derived from
the target's own definition are excluded: for the wall target m ≥ 3, these are the cyclotomic factors and the
non-Tate factor. This is the mask of S1. The feature names are generic: `hull(vp)` is the lower convex hull of the
p-adic valuations of the coefficients, `sq(·)` is "is a rational square", `leg(·)` is a Legendre symbol.

**Sign laws.** ε = (c·f(t)/p) is searched over f ∈ {t, 1 − t, t(1 − t), −t} and small c, on the decided rows (ε from
s₃ or from Weil uniqueness). It is then applied to the ambiguous rows, with the check that it picks a Weil-consistent
candidate there (held-out consistency).

**Hasse–Witt.** Truncated hypergeometric series A_p(z) = Σ_{k<p} ∏_j (α_j)_k / k!^n · z^k (mod p). The engine searches
normalizations z = s(t) and a constant λ such that H_p(t) ≡ λ A_p(s(t)) (mod p) for every t (the first Hasse
invariant). It then examines the second invariant h₂(t) = (H_p(t)² − H_{p²}(t))/(2p) mod p:
* the degree of its interpolating polynomial on F_p ∖ {0, 1};
* its constant term;
* its zero set, compared with the points where the second coefficient of the Frobenius quartic has v_p ≥ 2.

**Lifting.** The sign law and the locating law are re-derived per family. A law lifts when the same template (the
same feature conjunction, and the same shape c·f) fits every family.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from typing import Any

from gaimua.discover import seeds as SE
from gaimua.discover import vocab as V


def _shapes() -> dict[str, Any]:
    return {
        k: (lambda t, p, poly=tuple((tuple(tuple(x) for x in m), c) for m, c in v): int(V.ev(poly, {"t": t})))
        for k, v in SE.load("abduct-sign-shapes").items()
    }


def leg(x: int, p: int) -> int:
    x %= p
    return 0 if x == 0 else (1 if pow(x, (p - 1) // 2, p) == 1 else -1)


def is_sq(x: F) -> bool:
    if x < 0:
        return False
    return isqrt(x.numerator) ** 2 == x.numerator and isqrt(x.denominator) ** 2 == x.denominator


def sign_law(rows: list[dict[str, Any]]) -> dict[str, Any]:
    dec = [r for r in rows if r.get("ok") and r.get("eps") is not None]
    fits = []
    SIGN_F = _shapes()
    for fname, f in SIGN_F.items():
        for c in SE.load("abduct-sign-constants"):
            if all(leg(c * f(r["t"], r["p"]), r["p"]) == r["eps"] for r in dec if leg(c * f(r["t"], r["p"]), r["p"])):
                fits.append((abs(c), len(fname), fname, c))
    fits.sort()
    best = fits[0] if fits else None
    out: dict[str, Any] = {
        "decided": len(dec),
        "fits": [(x[2], x[3]) for x in fits[:6]],
        "law": (best[2], best[3]) if best else None,
    }
    amb = [r for r in rows if r.get("ok") and r.get("eps") is None]
    if best:
        _, _, fname, c = best
        f = SIGN_F[fname]
        consistent = sum(
            1 for r in amb if any(cd["eps"] == leg(c * f(r["t"], r["p"]), r["p"]) for cd in r["candidates"])
        )
        out["ambiguous"] = len(amb)
        out["law_consistent_on_ambiguous"] = consistent
    return out


def fill(rows: list[dict[str, Any]], law: tuple[str, int]) -> list[dict[str, Any]]:
    fname, c = law
    f = _shapes()[fname]
    out = []
    for r in rows:
        if not r.get("ok"):
            continue
        if r.get("eps") is None:
            e = leg(c * f(r["t"], r["p"]), r["p"])
            cd = [x for x in r["candidates"] if x["eps"] == e]
            if not cd:
                continue
            r = {**r, **cd[0], "eps_source": "law(E63)"}  # noqa: PLW2901
        out.append(r)
    return out


def excluded() -> set[str]:
    return set(SE.load("abduct-excluded-fields"))


def features(r: dict[str, Any]) -> dict[str, Any]:
    """Legacy (v15 replay): the nine features R3 chose (seed abduct-features-v15). v16.1 uses vocab.laws."""
    p, t = r["p"], r["t"]
    hull = tuple(r["newton_quartic"])
    fe = {
        f"hull(vp)={hull}": True,
        "sq(disc22)": is_sq(F(r["split22_disc"])),
        "vp(c2)>=2": r["coeff_vp"][2] >= 2,
        "vp(c1)=0": r["coeff_vp"][1] == 0,
        "eps=+1": r["eps"] == 1,
        "eps=-1": r["eps"] == -1,
        "leg(t)=1": leg(t, p) == 1,
        "leg(1-t)=1": leg(1 - t, p) == 1,
        "leg(-t)=1": leg(-t, p) == 1,
    }
    return fe


def locate(rows: list[dict[str, Any]], target: Any, train: Any, max_len: int = 2) -> dict[str, Any]:
    tr = [r for r in rows if train(r)]
    ho = [r for r in rows if not train(r)]
    F_tr = [features(r) for r in tr]
    F_ho = [features(r) for r in ho]
    Y_tr = [target(r) for r in tr]
    Y_ho = [target(r) for r in ho]
    atoms = sorted({k for f in F_tr + F_ho for k in f})

    def val(f: dict[str, Any], a: str) -> bool:
        return bool(f.get(a, False))

    laws = []
    for n in range(1, max_len + 1):
        for conj in combinations(atoms, n):
            if all(all(val(f, a) for a in conj) == y for f, y in zip(F_tr, Y_tr, strict=True)):
                ok_ho = all(all(val(f, a) for a in conj) == y for f, y in zip(F_ho, Y_ho, strict=True))
                laws.append({"law": list(conj), "train_ok": True, "held_out_ok": ok_ho})
        if any(x["held_out_ok"] for x in laws):
            break
    necessary = []
    for a in atoms:
        pos = [val(f, a) for f, y in zip(F_tr + F_ho, Y_tr + Y_ho, strict=True) if y]
        allr = [val(f, a) for f in F_tr + F_ho]
        if pos and all(pos) and sum(allr) < 0.2 * len(allr):
            necessary.append({"atom": a, "support": sum(allr), "of": len(allr)})
    if sum(Y_tr) + sum(Y_ho) == 0:
        laws = []
    return {
        "train": len(tr),
        "held_out": len(ho),
        "targets": sum(Y_tr) + sum(Y_ho),
        "laws": [x for x in laws if x["held_out_ok"]],
        "train_only": [x for x in laws if not x["held_out_ok"]][:5],
        "necessary": necessary,
    }


# ---- Hasse–Witt (E64)


def trunc_series(alpha: list[F], p: int) -> list[int]:
    inv = lambda x: pow(x % p, p - 2, p)  # noqa: E731
    al = [a.numerator * inv(a.denominator) % p for a in alpha]
    n = len(alpha)
    c = [1]
    for k in range(1, p):
        num = 1
        for a in al:
            num = num * ((a + k - 1) % p) % p
        c.append(c[-1] * num * inv(pow(k, n, p)) % p)
    return c


def peval(c: list[int], z: int, p: int) -> int:
    s = 0
    for x in reversed(c):
        s = (s * z + x) % p
    return s


def norms() -> dict[str, Any]:
    return {k: (lambda t, p, m=tuple(v): V.apply_mobius(m, t, p)) for k, v in SE.load("abduct-normalizations").items()}


def interp_degree(xs: list[int], ys: list[int], p: int) -> int:
    n = len(xs)
    coef = [y % p for y in ys]
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            coef[i] = (coef[i] - coef[i - 1]) * pow((xs[i] - xs[i - j]) % p, p - 2, p) % p
    d = n - 1
    while d > 0 and coef[d] % p == 0:
        d -= 1
    return d


def hasse_witt(rows: list[dict[str, Any]], alpha: list[F]) -> dict[str, Any]:
    primes = sorted({r["p"] for r in rows})
    first = {}
    for name, s in norms().items():
        ok = True
        lam_all = set()
        for p in primes:
            c = trunc_series(alpha, p)
            R = [r for r in rows if r["p"] == p]
            lam = {r["H_p"] % p * pow(peval(c, s(r["t"], p), p), p - 2, p) % p for r in R if peval(c, s(r["t"], p), p)}
            zeros = all((r["H_p"] % p == 0) == (peval(c, s(r["t"], p), p) == 0) for r in R)
            if len(lam) != 1 or not zeros:
                ok = False
                break
            lam_all |= lam
        first[name] = {"fits": ok, "lambda": sorted(lam_all) if ok else None}
    second = []
    for p in primes:
        R = [r for r in rows if r["p"] == p]
        if any((r["H_p"] ** 2 - r["H_p2"]) % (2 * p) for r in R):
            second.append({"p": p, "integral": False})
            continue
        xs = [r["t"] for r in R]
        h2 = [((r["H_p"] ** 2 - r["H_p2"]) // (2 * p)) % p for r in R]
        deg = interp_degree(xs, h2, p)
        zeros = {r["t"] for r, h in zip(R, h2, strict=True) if h == 0}
        jumps = {r["t"] for r in R if r.get("coeff_vp") and r["coeff_vp"][2] >= 2}
        second.append(
            {
                "p": p,
                "integral": True,
                "degree": deg,
                "half": (p - 1) // 2,
                "zeros": sorted(zeros),
                "jump_points": sorted(jumps),
                "zeros_are_jumps": zeros == jumps,
            }
        )
    return {
        "first_invariant": first,
        "first_law": next((k for k, v in first.items() if v["fits"]), None),
        "second_invariant": second,
        "second_law_degree_half": all(x.get("degree") == x.get("half") for x in second if x.get("integral")),
        "second_law_zero_locus": all(x.get("zeros_are_jumps") for x in second if x.get("integral")),
    }


def trace_functionals(rows: list[dict[str, Any]], target: Any, coeff: int = 2) -> dict[str, Any]:
    """E64 search (the optimization of cycle v15): integer combinations h = (x·H_p² + y·H_{p²})/(z·p) that are integral
    for every t and every p, read mod p, and whose zero set is the target set at every prime. The search space is
    x, y ∈ [−coeff, coeff] and z ∈ {1, 2}."""
    primes = sorted({r["p"] for r in rows})
    hits = []
    for x in range(-coeff, coeff + 1):
        for y in range(-coeff, coeff + 1):
            if x == 0 and y == 0:
                continue
            for z in (1, 2):
                ok = True
                for p in primes:
                    R = [r for r in rows if r["p"] == p]
                    for r in R:
                        num = x * r["H_p"] ** 2 + y * r["H_p2"]
                        if num % (z * p):
                            ok = False
                            break
                        if ((num // (z * p)) % p == 0) != bool(target(r)):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    hits.append({"x": x, "y": y, "z": z})
    return {"searched": (2 * coeff + 1) ** 2 * 2 - 2, "hits": hits}


def block_ranks(rows: list[dict[str, Any]]) -> dict[str, Any]:
    """E70 on data: the Frobenius eigenvalue blocks of the Tate part (multiplicity of each root of unity)."""
    out: dict[int, int] = {}
    worst = []
    for r in rows:
        if r.get("m", 1) < 2:
            continue
        blocks = {"eps": 1}
        for k, v in r["cyclotomic"].items():
            blocks[k] = blocks.get(k, 0) + v * (1 if k in ("1", "2") else 1)
        # eigenvalue +1 block: ε = +1 line plus the (u−1) factors; −1 block likewise
        plus = (1 if r["eps"] == 1 else 0) + r["cyclotomic"].get("1", 0)
        minus = (1 if r["eps"] == -1 else 0) + r["cyclotomic"].get("2", 0)
        mx = max(plus, minus)
        out[mx] = out.get(mx, 0) + 1
        if mx >= 4:
            worst.append((r["p"], r["t"], plus, minus))
    return {"max_block_rank_counts": out, "rank_ge_4": worst}


__all__ = ["block_ranks", "features", "fill", "hasse_witt", "leg", "locate", "sign_law", "trunc_series"]
