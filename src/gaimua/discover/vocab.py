"""Library-vocabulary grammar (E82, plan v16.1 Y2): engine-general.

Before v16.1 the abduction features were a hand-written list (`abduct.features`: nine names chosen by R3), the
sign-law shapes and the normalizations were tables, and the trace functionals lived in a fixed box. Here the
vocabulary is **generated from the data's own types**:

* **fields** — the numeric fields of the records are found by type (int, rational, rational written "a/b"); the
  caller names only the fields to withhold (the target and what is derived from it: the mask);
* **the modulus** — a field whose values are all primes is the residue characteristic of the record;
* **terms** — polynomials in the fields with small integer coefficients, enumerated in order of description length
  (number of terms, then size of coefficients, then degree);
* **predicates** — the general predicates of a rational number that the arithmetic library provides: rational
  square, sign, zero, Legendre symbol at the modulus, p-adic valuation thresholds;
* **atoms** = predicate ∘ term. Laws are conjunctions of atoms, found by first collecting the *necessary* atoms (true
  on every target row) and then the shortest conjunctions equivalent to the target on the training rows, validated
  on the held-out rows;
* **sign laws** — the term f with Legendre(f, p) = target on the decided rows;
* **normalizations** — Möbius maps t ↦ (αt + β)/(γt + δ) with small integer entries;
* **functionals** — polynomials in chosen fields, divided by d·p, whose zero set mod p is a target set;
* **set laws** — a term E with target(r) = primes(E(r)) ∪ C for a small fixed C (where the token "p" stands for the
  record's modulus).

The only fixed parts are the arithmetic predicates and operations (the "physics": they are mathematics, not
choices about the problem) and the description-length order. Nothing names the problem.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from typing import Any

Mono = tuple[tuple[str, int], ...]
Poly = tuple[tuple[Mono, int], ...]


# ---- arithmetic physics


def as_q(x: Any) -> F | None:
    if isinstance(x, bool):
        return None
    if isinstance(x, int):
        return F(x)
    if isinstance(x, F):
        return x
    if isinstance(x, float):
        return None
    if isinstance(x, str):
        try:
            return F(x)
        except (ValueError, ZeroDivisionError):
            return None
    return None


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def primes_of(n: int) -> set[int]:
    n = abs(n)
    out, d = set(), 2
    while d * d <= n:
        while n % d == 0:
            out.add(d)
            n //= d
        d += 1
    if n > 1:
        out.add(n)
    return out


def vp(x: F, p: int) -> float:
    if x == 0:
        return float("inf")
    v, n, d = 0, x.numerator, x.denominator
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


def is_sq(x: F) -> bool:
    return x >= 0 and isqrt(x.numerator) ** 2 == x.numerator and isqrt(x.denominator) ** 2 == x.denominator


def legendre(x: F, p: int) -> int | None:
    if x == 0 or x.denominator % p == 0:
        return None
    n = x.numerator * pow(x.denominator, p - 2, p) % p
    if n == 0:
        return 0
    return 1 if pow(n, (p - 1) // 2, p) == 1 else -1


# ---- fields and terms


def numeric_fields(rows: list[dict[str, Any]], withhold: set[str]) -> list[str]:
    keys = sorted({k for r in rows for k in r} - withhold)
    return [k for k in keys if all(as_q(r.get(k)) is not None for r in rows)]


def modulus_field(rows: list[dict[str, Any]], fields: list[str]) -> str | None:
    for k in fields:
        vals = {int(as_q(r[k])) for r in rows if as_q(r[k]).denominator == 1}  # pyright: ignore[reportArgumentType, reportOptionalMemberAccess]
        if len(vals) > 1 and all(is_prime(v) for v in vals) and all(as_q(r[k]).denominator == 1 for r in rows):  # pyright: ignore[reportOptionalMemberAccess]
            return k
    return None


def monomials(vars_: list[str], max_deg: int) -> list[Mono]:
    out: list[Mono] = [()]
    for d in range(1, max_deg + 1):
        for combo in product(vars_, repeat=d):
            m: dict[str, int] = {}
            for v in combo:
                m[v] = m.get(v, 0) + 1
            mono = tuple(sorted(m.items()))
            if mono not in out:
                out.append(mono)
    return out


def polys(vars_: list[str], max_deg: int = 2, max_terms: int = 3, max_coeff: int = 4) -> Iterator[Poly]:
    """Polynomials in order of description length: terms, then Σ|c|, then degree."""
    monos = monomials(vars_, max_deg)
    cands = []
    for k in range(1, max_terms + 1):
        for ms in combinations(monos, k):
            for cs in product([c for c in range(-max_coeff, max_coeff + 1) if c], repeat=k):
                if cs[0] < 0 and k == 1 and cs[0] != -1:
                    continue
                cost = (k, sum(abs(c) for c in cs), sum(e for m in ms for _, e in m))
                cands.append((cost, tuple(zip(ms, cs, strict=True))))
    cands.sort(key=lambda x: x[0])
    for _, p in cands:
        yield p


def show(p: Poly) -> str:
    s = []
    for m, c in p:
        mono = "·".join(v if e == 1 else f"{v}^{e}" for v, e in m) or "1"
        s.append(f"{c}" if mono == "1" else (mono if c == 1 else (f"-{mono}" if c == -1 else f"{c}·{mono}")))
    return " + ".join(s).replace("+ -", "- ")


def ev(p: Poly, r: dict[str, Any]) -> F:
    tot = F(0)
    for m, c in p:
        x = F(c)
        for v, e in m:
            x *= as_q(r[v]) ** e  # pyright: ignore[reportOptionalOperand]
        tot += x
    return tot


# ---- predicates and atoms


def predicates(mod: str | None, vmin: int = -4, vmax: int = 4) -> list[tuple[str, Callable[[F, dict[str, Any]], bool]]]:
    out: list[tuple[str, Callable[[F, dict[str, Any]], bool]]] = [
        ("sq", lambda x, r: is_sq(x)),
        ("pos", lambda x, r: x > 0),
        ("zero", lambda x, r: x == 0),
    ]
    if mod:
        out.append(("leg=+1", lambda x, r: legendre(x, int(r[mod])) == 1))
        out.append(("leg=-1", lambda x, r: legendre(x, int(r[mod])) == -1))
        for k in range(vmin, vmax + 1):
            out.append((f"v_{mod}>={k}", lambda x, r, k=k: vp(x, int(r[mod])) >= k))
    return out


def atoms(
    rows: list[dict[str, Any]],
    withhold: set[str],
    max_deg: int = 2,
    max_terms: int = 3,
    max_coeff: int = 4,
    term_vars: list[str] | None = None,
) -> Iterator[tuple[str, Callable[[dict[str, Any]], bool], int]]:
    fields = numeric_fields(rows, withhold)
    mod = modulus_field(rows, fields)
    vars_ = term_vars or [f for f in fields if f != mod]
    preds = predicates(mod)
    for rank, p in enumerate(polys(vars_, max_deg, max_terms, max_coeff)):
        for pn, pf in preds:
            yield (f"{pn}({show(p)})", (lambda r, p=p, pf=pf: pf(ev(p, r), r)), rank)


def laws(
    rows: list[dict[str, Any]],
    target: Callable[[dict[str, Any]], bool],
    train: Callable[[dict[str, Any]], bool],
    withhold: set[str],
    max_len: int = 2,
    budget_atoms: int = 200000,
    **kw: Any,
) -> dict[str, Any]:
    """Necessary atoms on the target rows, then the shortest conjunctions equivalent to the target (train), checked
    on the held-out rows."""
    pos = [r for r in rows if target(r)]
    if not pos:
        return {"targets": 0, "laws": []}
    nec: list[tuple[str, Callable[[dict[str, Any]], bool], int]] = []
    seen = 0
    for name, f, rank in atoms(rows, withhold, **kw):
        seen += 1
        if seen > budget_atoms:
            break
        try:
            if all(f(r) for r in pos):
                nec.append((name, f, rank))
        except (ZeroDivisionError, ValueError, KeyError):
            continue
    tr = [r for r in rows if train(r)]
    ho = [r for r in rows if not train(r)]
    ytr = [target(r) for r in tr]
    yho = [target(r) for r in ho]
    vec_tr, vec_ho, keep = {}, {}, []
    for name, f, rank in nec:
        try:
            v = [f(r) for r in tr]
        except (ZeroDivisionError, ValueError):
            continue
        if all(v):
            continue  # true everywhere: no information
        key = tuple(v)
        if key in vec_tr.values():
            continue  # same truth vector as a shorter atom
        vec_tr[name] = key
        vec_ho[name] = [f(r) for r in ho]
        keep.append((name, rank))
    found = []
    for n in range(1, max_len + 1):
        for conj in combinations(keep, n):
            names = [c[0] for c in conj]
            if all(all(vec_tr[a][i] for a in names) == y for i, y in enumerate(ytr)):
                ok = all(all(vec_ho[a][i] for a in names) == y for i, y in enumerate(yho))
                found.append({"law": names, "held_out_ok": ok, "cost": sum(c[1] for c in conj)})
        if any(x["held_out_ok"] for x in found):
            break
    found.sort(key=lambda x: (not x["held_out_ok"], len(x["law"]), x["cost"]))
    return {
        "atoms_seen": seen,
        "necessary": len(nec),
        "informative": len(keep),
        "targets": len(pos),
        "train": len(tr),
        "held_out": len(ho),
        "laws": [x for x in found if x["held_out_ok"]][:5],
        "train_only": [x for x in found if not x["held_out_ok"]][:3],
    }


def sign_laws(
    rows: list[dict[str, Any]],
    value: Callable[[dict[str, Any]], int | None],
    withhold: set[str],
    term_vars: list[str],
    max_deg: int = 2,
    max_terms: int = 2,
    max_coeff: int = 30,
    first: int = 6,
) -> dict[str, Any]:
    """Terms f with Legendre(f, p) = value on every decided row where f is a unit."""
    fields = numeric_fields(rows, withhold)
    mod = modulus_field(rows, fields)
    dec = [r for r in rows if value(r) is not None]
    hits = []
    for p in polys(term_vars, max_deg, max_terms, max_coeff):
        good, used = True, 0
        for r in dec:
            lg = legendre(ev(p, r), int(r[mod]))  # pyright: ignore[reportArgumentType]
            if lg in (None, 0):
                continue
            used += 1
            if lg != value(r):
                good = False
                break
        if good and used >= max(10, len(dec) // 2):
            hits.append({"term": show(p), "poly": p, "rows_used": used})
            if len(hits) >= first:
                break
    return {"modulus": mod, "decided": len(dec), "laws": hits}


def mobius(max_coeff: int = 1) -> Iterator[tuple[str, tuple[int, int, int, int]]]:
    seen = set()
    rng = range(-max_coeff, max_coeff + 1)
    cands = sorted(product(rng, rng, rng, rng), key=lambda m: (sum(abs(x) for x in m), m))
    for a, b, c, d in cands:
        if a * d - b * c == 0:
            continue
        key = (a, b, c, d)
        neg = (-a, -b, -c, -d)
        if neg in seen:
            continue
        seen.add(key)
        yield (f"({a}t+{b})/({c}t+{d})".replace("+-", "-"), key)


def apply_mobius(m: tuple[int, int, int, int], t: int, p: int) -> int | None:
    a, b, c, d = m
    den = (c * t + d) % p
    if den == 0:
        return None
    return (a * t + b) * pow(den, p - 2, p) % p


def functionals(
    rows: list[dict[str, Any]],
    target: Callable[[dict[str, Any]], bool],
    term_vars: list[str],
    mod: str,
    divisors: tuple[int, ...] = (1, 2),
    max_deg: int = 2,
    max_terms: int = 2,
    max_coeff: int = 2,
) -> dict[str, Any]:
    """Polynomials h in `term_vars` with h/(d·p) integral on every row and zero mod p exactly on the target rows."""
    hits, tried = [], 0
    for poly in polys(term_vars, max_deg, max_terms, max_coeff):
        if all(sum(e for _, e in m) == 0 for m, _ in poly):
            continue
        for d in divisors:
            tried += 1
            ok = True
            for r in rows:
                p = int(r[mod])
                x = ev(poly, r)
                if x.denominator != 1 or x.numerator % (d * p):
                    ok = False
                    break
                if ((x.numerator // (d * p)) % p == 0) != bool(target(r)):
                    ok = False
                    break
            if ok:
                hits.append({"functional": f"({show(poly)})/({d}·{mod})", "poly": poly, "d": d})
    return {"tried": tried, "hits": hits}


def odd_primes_of(x: F) -> set[int]:
    """The support of the square class: primes with odd valuation."""
    return {q for q in primes_of(x.numerator) | primes_of(x.denominator) if vp(x, q) % 2}


def set_laws(
    rows: list[dict[str, Any]],
    target: Callable[[dict[str, Any]], set[int]],
    term_vars: list[str],
    mod: str,
    max_deg: int = 2,
    max_terms: int = 3,
    max_coeff: int = 4,
    max_const: int = 3,
    first: int = 5,
) -> dict[str, Any]:
    """Terms E with target(r) = S(E(r)) ∪ C for one small set C (the token 'p' stands for the modulus), where the
    support S is all primes of E or the primes of odd valuation (the square-class support)."""
    hits = []
    for support, sfun in (
        ("primes", lambda x: primes_of(x.numerator) | primes_of(x.denominator)),
        ("odd primes", odd_primes_of),
    ):
        hits += _set_laws(rows, target, term_vars, mod, max_deg, max_terms, max_coeff, max_const, first, support, sfun)
        if hits:
            break
    return {"laws": hits}


def _set_laws(
    rows: list[dict[str, Any]],
    target: Callable[[dict[str, Any]], set[int]],
    term_vars: list[str],
    mod: str,
    max_deg: int,
    max_terms: int,
    max_coeff: int,
    max_const: int,
    first: int,
    support: str,
    sfun: Callable[[F], set[int]],
) -> list[dict[str, Any]]:
    hits = []
    for poly in polys(term_vars, max_deg, max_terms, max_coeff):
        diff: set[Any] = set()
        ok = True
        for r in rows:
            p = int(r[mod])
            x = ev(poly, r)
            if x == 0:
                ok = False
                break
            ps = sfun(x)
            tg = target(r)
            if not ps <= tg | {p}:
                ok = False
                break
            d = {("p" if q == p else q) for q in tg - ps}
            diff |= d
            if len(diff) > max_const:
                ok = False
                break
        if ok:
            hits.append({"term": show(poly), "support": support, "constant": sorted(diff, key=str), "poly": poly})
            if len(hits) >= first:
                break
    return hits


__all__ = [
    "apply_mobius",
    "as_q",
    "atoms",
    "ev",
    "functionals",
    "is_sq",
    "laws",
    "legendre",
    "mobius",
    "modulus_field",
    "numeric_fields",
    "odd_primes_of",
    "polys",
    "primes_of",
    "set_laws",
    "show",
    "sign_laws",
    "vp",
]
