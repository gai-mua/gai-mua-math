"""Bridges between worlds decided by the engine's local-invariant layer (M5, E-2; T3-ATTACK-PLAN §10.2, §11).

A **rational K3 bridge** for a fourfold `X` of `K3^[2]` type in characteristic 0 is a K3 surface `S` with a rational
Hodge isometry `T(X)_Q ≅ T(S)_Q`. It exists exactly when `T(X)_Q` (rank `r`, signature `(2, r − 2)`) embeds in the
rational K3 lattice `Λ_Q = ⟨1⟩³ ⊕ ⟨−1⟩¹⁹`, that is, when there is a complement `W` of rank `n = 22 − r` and signature
`(1, n − 1)` with `T ⊕ W ≅ Λ_Q` (then a K3 surface with `T(S)_Q = T(X)_Q` exists by the surjectivity of the period
map, and it is projective because `W` has a class of positive square; Markman 2022 makes the isometry algebraic).
Two rational quadratic spaces are isometric when their ranks, discriminants, signatures and Hasse invariants at every
prime agree (Hasse–Minkowski, a literature input). At a prime not dividing 2 and the entries, both Hasse invariants
are 1, so only the primes of `2 · ∏ entries` are checked.

The engine (ring R2) searches for `W`; the kernel (ring R1) checks the witness with `GaiMua.Attack.hasse`,
`GaiMua.Attack.signs` and `GaiMua.Attack.disc` (`certify`). When no `W` exists, the engine returns the certified
reason: the signature (rank `r ≥ 22`, or a complement with negative entries), or a prime where the required local
form of rank 1 or 2 does not exist (Serre, *A Course in Arithmetic*, Ch. IV, Prop. 6: rank 1 needs `ε = 1`; rank 2
needs `d ≠ −1` or `ε = 1` in `Q_p^×/Q_p^{×2}`; rank ≥ 3 always exists, Prop. 7).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from itertools import product
from math import isqrt
from typing import Any

from gaimua.attack.localinv import hasse, hilbert, sq_class

TARGET: tuple[int, ...] = (1, 1, 1) + (-1,) * 19


def prime_factors(a: int) -> set[int]:
    a, out, p = abs(a), set(), 2
    while p * p <= a:
        while a % p == 0:
            out.add(p)
            a //= p
        p += 1
    if a > 1:
        out.add(a)
    return out


def squarefree(a: int) -> int:
    s = -1 if a < 0 else 1
    a = abs(a)
    out, p = 1, 2
    while p * p <= a:
        e = 0
        while a % p == 0:
            a //= p
            e += 1
        if e % 2:
            out *= p
        p += 1
    return s * out * a


def is_square(a: int) -> bool:
    return a >= 0 and isqrt(a) ** 2 == a


def disc(f: tuple[int, ...]) -> int:
    d = 1
    for x in f:
        d *= x
    return d


def places(*fs: tuple[int, ...]) -> list[int]:
    ps = {2}
    for f in fs:
        for x in f:
            ps |= prime_factors(x)
    return sorted(ps)


@dataclass(slots=True)
class BridgeDecision:
    T: tuple[int, ...]
    exists: bool
    W: tuple[int, ...] = ()
    reason: str = ""
    obstruction: dict[str, Any] = field(default_factory=dict[str, Any])
    certified: bool = False
    receipt: dict[str, Any] = field(default_factory=dict[str, Any])


def matches(T: tuple[int, ...], W: tuple[int, ...]) -> bool:
    f = T + W
    if len(f) != len(TARGET) or not is_square(-disc(f)):
        return False
    if (sum(1 for x in f if x > 0), sum(1 for x in f if x < 0)) != (3, 19):
        return False
    return all(hasse(f, p) == hasse(TARGET, p) for p in places(f))


def candidates(bound: int, positive: bool) -> list[int]:
    vals = sorted({squarefree(x) for x in range(1, bound + 1)})
    return vals if positive else [-v for v in vals]


def decide(T: tuple[int, ...], bound: int = 30) -> BridgeDecision:
    """Whether `T` (a transcendental lattice, diagonal over Q) has a rational K3 bridge, with a witness or a reason."""
    r = len(T)
    sp, sn = sum(1 for x in T if x > 0), sum(1 for x in T if x < 0)
    n = 22 - r
    a, b = 3 - sp, 19 - sn
    if n < 0 or a < 0 or b < 0:
        return BridgeDecision(
            T, False, reason="signature", obstruction={"rank": r, "signature": [sp, sn], "needed_complement": [a, b]}
        )
    if n == 0:
        ok = matches(T, ())
        return BridgeDecision(T, ok, (), "" if ok else "local", {} if ok else {"rank": 0})
    # free slots: at most three entries searched, the rest ±1
    free = min(n, 3)
    pos_free = min(a, free)
    neg_free = free - pos_free
    if neg_free > b:
        neg_free, pos_free = b, free - b
    fixed = (1,) * (a - pos_free) + (-1,) * (b - neg_free)
    pools = [candidates(bound, True)] * pos_free + [candidates(bound, False)] * neg_free
    for combo in product(*pools):
        W = tuple(combo) + fixed
        if matches(T, W):
            return BridgeDecision(T, True, W)
    if n == 1:
        w = squarefree(-disc(T))
        if (w > 0) != (a == 1):
            return BridgeDecision(T, False, reason="signature", obstruction={"complement": w})
        for p in places(T, (w,)):
            if hasse(T + (w,), p) != hasse(TARGET, p):
                return BridgeDecision(T, False, reason="local", obstruction={"prime": p, "rank": 1, "complement": w})
    if n == 2:
        dW = squarefree(-disc(T))
        for p in places(T, (dW,)):
            # required Hasse invariant of W at p: ε(Λ) = ε(T) ε(W) (d_T, d_W)_p
            epsW = hasse(TARGET, p) * hasse(T, p) * hilbert(disc(T), dW, p)
            if sq_class(dW, p) == sq_class(-1, p) and epsW == -1:
                return BridgeDecision(T, False, reason="local", obstruction={"prime": p, "rank": 2, "disc": dW})
    return BridgeDecision(T, False, reason="not found within the bound", obstruction={"bound": bound})


def lean_list(f: tuple[int, ...]) -> str:
    return "[" + ", ".join(f"({x} : ℤ)" for x in f) + "]"


def certify(call: Any, dec: BridgeDecision) -> BridgeDecision:
    """The kernel's check of a found witness: Hasse invariants at the primes of the entries and 2, the signature, and
    the discriminant up to a square."""
    if not dec.exists:
        return dec
    f = dec.T + dec.W
    c = isqrt(-disc(f))
    ps = places(f)
    stmt = (
        f"(∀ p ∈ ({ps} : List ℕ), GaiMua.Attack.hasse {lean_list(f)} p = GaiMua.Attack.hasse {lean_list(TARGET)} p)"
        f" ∧ GaiMua.Attack.signs {lean_list(f)} = GaiMua.Attack.signs {lean_list(TARGET)}"
        f" ∧ -(GaiMua.Attack.disc {lean_list(f)}) = {c} * {c}"
    )
    res = call("check", {"statement": stmt, "proof": "by decide +kernel", "heartbeats": 40000000})
    out = res.get("outcome") or {}
    dec.certified = out.get("tag") == "Success"
    dec.receipt = {
        "statement": stmt,
        "tag": out.get("tag"),
        "detail": str(out.get("detail", ""))[:300],
        "kernel_consistency_hash": res.get("kernel_consistency_hash"),
    }
    return dec
