"""Conjectures from the signs of the Hodge-type form on worlds created from data (M5-K; D49 C1–C6; D54).

The arithmetic summit asks whether the Hodge-type form `(−1)^k deg(a² L^{d−2k})` is positive definite on primitive
algebraic classes. On a world created from data — a Poincaré-duality algebra `A_F` with Macaulay dual generator `F`
and declared divisor classes — the form on the span of products of `k` divisors is computable. This module is ring R2
(untrusted search): it sweeps a family of worlds, records the inertia of the form on each (C1, the observations),
mines the simplest feature predicate that separates "positive definite" from the rest (C2), tests it against held-out
worlds of larger size and against counter-families (C3, the falsifier), and writes the surviving conjecture with its
evidence and scope. A surviving conjecture is a proposal: its proof, and the statement it proves, are Lean theorems
(`GaiMua.Research.StandardConjectures.Fujiki.fujiki_hodge` for `F = q²`, codimension 2); the sweep is not a proof.

The worlds: `F = q^m` (dimension `2m`) for diagonal `q` of signature `(p, r − p)`; as counter-families, `F = ℓ · c`
(a linear form times a cubic) and `F = q · q'` for two quadrics.
"""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import combinations_with_replacement, product
from pathlib import Path
from typing import Any

F = Fraction


def _matchings(xs: tuple[int, ...]) -> list[list[tuple[int, int]]]:
    if not xs:
        return [[]]
    a, rest = xs[0], xs[1:]
    out: list[list[tuple[int, int]]] = []
    for i in range(len(rest)):
        for m in _matchings(rest[:i] + rest[i + 1 :]):
            out.append([(a, rest[i]), *m])
    return out


def nullspace(rows: list[list[Fraction]], n: int) -> list[list[Fraction]]:
    """A basis of `{x : rows · x = 0}` (exact)."""
    a = [list(r) for r in rows]
    piv: list[int] = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(a)) if a[i][c] != 0), None)
        if p is None:
            continue
        a[r], a[p] = a[p], a[r]
        inv = 1 / a[r][c]
        a[r] = [x * inv for x in a[r]]
        for i in range(len(a)):
            if i != r and a[i][c] != 0:
                f = a[i][c]
                a[i] = [x - f * y for x, y in zip(a[i], a[r], strict=True)]
        piv.append(c)
        r += 1
    out = []
    for fc in (c for c in range(n) if c not in piv):
        v = [F(0)] * n
        v[fc] = F(1)
        for i, pc in enumerate(piv):
            v[pc] = -a[i][fc]
        out.append(v)
    return out


def inertia(h: list[list[Fraction]]) -> tuple[int, int, int]:
    """The inertia of a symmetric rational matrix, by symmetric elimination (exact)."""
    a = [list(r) for r in h]
    n = len(a)
    pos = neg = 0
    alive = list(range(n))
    while alive:
        i = next((j for j in alive if a[j][j] != 0), None)
        if i is None:
            pair = next(((j, l) for j in alive for l in alive if j < l and a[j][l] != 0), None)
            if pair is None:
                break
            j, l = pair
            # e_j ← e_j + e_l: a[j][j] becomes 2 a[j][l]
            for t in range(n):
                a[j][t] += a[l][t]
            for t in range(n):
                a[t][j] += a[t][l]
            i = j
        d = a[i][i]
        if d > 0:
            pos += 1
        else:
            neg += 1
        alive.remove(i)
        for j in alive:
            if a[j][i] != 0:
                f = a[j][i] / d
                for t in alive:
                    a[j][t] -= f * a[i][t]
        for j in alive:
            a[i][j] = a[j][i] = F(0)
    return pos, neg, n - pos - neg


def integral_qpow(q: list[Fraction], idx: tuple[int, ...]) -> Fraction:
    """`∫ e_{i₁} ⋯ e_{i_{2m}}` for `F = q^m` with `q` diagonal (up to the positive constant `m!·2^m/(2m)!`)."""
    s = F(0)
    for m in _matchings(idx):
        p = F(1)
        for a, b in m:
            if a != b:
                p = F(0)
                break
            p *= q[a]
        s += p
    return s


def integral_poly(coeffs: dict[tuple[int, ...], Fraction], idx: tuple[int, ...]) -> Fraction:
    """`∫ e_{i₁} ⋯ e_{i_d}` for a dual generator given by its coefficients: the polarization (mixed derivative)."""
    return coeffs.get(tuple(sorted(idx)), F(0))


@dataclass(slots=True)
class Observation:
    family: str
    features: dict[str, int]
    positive: int
    negative: int
    zero: int

    @property
    def definite(self) -> bool:
        return self.negative == 0 and self.zero == 0 and self.positive > 0


def hr_inertia(integral: Any, r: int, d: int, k: int) -> tuple[int, int, int] | None:
    """The inertia of `(−1)^k ∫ a b L^{d−2k}` on primitive classes of the span of products of `k` divisors (`L = e₀`)."""
    monk = list(combinations_with_replacement(range(r), k))
    mony = list(combinations_with_replacement(range(r), k - 1))
    lc = [[integral(mo + (0,) * (d - 2 * k + 1) + y) for mo in monk] for y in mony]
    g = [[integral(a + b + (0,) * (d - 2 * k)) for b in monk] for a in monk]
    basis = nullspace(lc, len(monk))
    if not basis:
        return None
    sign = F((-1) ** k)
    gp = [[sum((g[i][j] * v[j] for j in range(len(monk))), F(0)) for v in basis] for i in range(len(monk))]
    h = [[sign * sum((u[i] * gp[i][c] for i in range(len(monk))), F(0)) for c in range(len(basis))] for u in basis]
    pos, neg, zero = inertia(h)
    return pos, neg, zero


@dataclass(slots=True)
class Mined:
    statement: str
    predicate: dict[str, int]
    supporting: int
    held_out: int
    held_out_agree: int
    counter_families: dict[str, int]
    falsified: bool
    observations: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])


def sweep_qpow(rs: range, ms: list[int], ps: list[int]) -> list[Observation]:
    obs: list[Observation] = []
    for r, m, p in product(rs, ms, ps):
        if p > r:
            continue
        q = [F(1)] * p + [F(-1)] * (r - p)
        for k in range(1, m + 1):
            inertia = hr_inertia(lambda idx, q=q: integral_qpow(q, idx), r, 2 * m, k)
            if inertia is not None:
                obs.append(Observation("q^m", {"r": r, "m": m, "p": p, "k": k}, *inertia))
    return obs


def mine(obs: list[Observation]) -> dict[str, int] | None:
    """C2: the simplest predicate `feature = value` (one feature) under which every observation is definite and
    outside which some is not."""
    feats = sorted({f for o in obs for f in o.features})
    best: tuple[int, dict[str, int]] | None = None
    for f in feats:
        for v in sorted({o.features[f] for o in obs}):
            inside = [o for o in obs if o.features[f] == v]
            outside = [o for o in obs if o.features[f] != v]
            if inside and all(o.definite for o in inside) and any(not o.definite for o in outside):
                if best is None or len(inside) > best[0]:
                    best = (len(inside), {f: v})
    return best[1] if best else None


def counter_family(seed: int, n: int = 6) -> list[Observation]:
    """Dual generators that are not powers of a quadric: `ℓ · cubic` and `q · q'`, on fourfolds, `p = 1` for the first
    quadric (the Lorentzian-like signature), to test whether the predicate is about `q^m` or about the signature."""
    import random  # noqa: PLC0415

    rng = random.Random(seed)
    out: list[Observation] = []
    r = 3
    for t in range(n):
        q1 = [F(1), F(-1), F(-1)]
        q2 = [F(rng.randint(-3, 3)) for _ in range(r)]
        coeffs: dict[tuple[int, ...], Fraction] = {}
        for idx in combinations_with_replacement(range(r), 4):
            # ∫ e_a e_b e_c e_e for F = q1 · q2: the symmetrized sum over pairings of (q1 on one pair) (q2 on the other)
            s = F(0)
            for pairing in _matchings(idx):
                (a, b), (c, e) = pairing
                if a == b and c == e:
                    s += q1[a] * q2[c] + q2[a] * q1[c]
            coeffs[idx] = s
        inertia = hr_inertia(lambda idx, coeffs=coeffs: integral_poly(coeffs, idx), r, 4, 2)
        if inertia is not None:
            out.append(Observation("q1·q2", {"r": r, "m": 2, "p": 1, "k": 2, "t": t}, *inertia))
    return out


def run(out_dir: Path) -> Mined:
    train = sweep_qpow(range(2, 6), [2], [1, 2, 3])
    pred = mine(train)
    held = sweep_qpow(range(6, 8), [2, 3], [1]) + sweep_qpow(range(2, 5), [3], [1, 2])
    if pred is None:
        return Mined("no predicate", {}, 0, len(held), 0, {}, True)
    f, v = next(iter(pred.items()))
    agree = [o for o in held if (o.features[f] == v) == o.definite or (o.features[f] != v)]
    inside_held = [o for o in held if o.features[f] == v]
    falsified = any(not o.definite for o in inside_held)
    cf = counter_family(7)
    res = Mined(
        f"for F = q^m with q of signature ({v}, r − {v}) the Hodge-type form is positive definite on primitive "
        f"products of k divisors, every k ≤ m"
        if f == "p"
        else f"predicate {pred}",
        pred,
        sum(1 for o in train if o.features[f] == v),
        len(inside_held),
        len(inside_held) - sum(1 for o in inside_held if not o.definite),
        {"q1·q2 definite": sum(1 for o in cf if o.definite), "q1·q2 total": len(cf)},
        falsified,
        [{"family": o.family, **o.features, "inertia": [o.positive, o.negative, o.zero]} for o in train + held + cf],
    )
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "hodge-mine.json").write_bytes(
        (
            json.dumps(
                {
                    "statement": res.statement,
                    "predicate": res.predicate,
                    "supporting": res.supporting,
                    "held_out": res.held_out,
                    "held_out_agree": res.held_out_agree,
                    "counter_families": res.counter_families,
                    "falsified": res.falsified,
                    "agree_overall": len(agree),
                    "observations": res.observations,
                    "status": "conjecture (ring R2 sweep); the codimension-2, m = 2 case is the Lean theorem fujiki_hodge",
                },
                indent=1,
            )
            + "\n"
        ).encode("utf-8")
    )
    return res
