"""Local invariants of quadratic forms over ℚ and the search for local-invariant obstructions (M3.5-PLAN §6.2, LT-Q).

The arithmetic summit (the Hodge-type standard conjecture in characteristic p) asks for the signature of an
intersection form that cannot be embedded in a real cohomology. Ancona's proof for abelian fourfolds reads the
signature off the other completions: the local invariants at the finite primes determine `s₊ − s₋` modulo 8 (through
the product formula), so the signature is decided when the rank is small. This module searches, among diagonal forms
with entries in a given set, for pairs with equal local data at the listed primes and different signatures; every
pair it finds is a *proposal*, judged by ring R1 (`judge local_invariant_obstruction`, `localInvariant_sound`).

The functions mirror `GaiMua.Attack` (Lean) so the search can group candidates before asking the kernel; the mirror
is untrusted (ring R3) and is checked against the kernel on every value it is used for (tests, and the kernel's
verdict on every proposed pair).
"""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
from itertools import combinations_with_replacement
from typing import Any, cast

from gaimua.attack.obstruction import CertifiedObstruction, ObstructionLedger, certify

Call = Callable[[str, dict[str, Any]], dict[str, Any]]


def split(p: int, a: int) -> tuple[int, int]:
    """`(α, u)` with `a = p^α u`, `p ∤ u` (a ≠ 0)."""
    alpha = 0
    while a != 0 and a % p == 0:
        a //= p
        alpha += 1
    return alpha, a


def legendre(u: int, p: int) -> int:
    """The Legendre symbol of a unit by Euler's criterion."""
    return 1 if pow(u % p, (p - 1) // 2, p) == 1 else -1


def hilbert(a: int, b: int, p: int) -> int:
    """`(a, b)_p` by the formulas of Serre, Ch. III, Thm. 1 (mirror of `GaiMua.Attack.hilbert`)."""
    alpha, u = split(p, a)
    beta, v = split(p, b)
    if p == 2:
        eps_u, eps_v = u % 4 == 3, v % 4 == 3
        om_u, om_v = u % 8 in (3, 5), v % 8 in (3, 5)
        e = (eps_u and eps_v) ^ ((alpha % 2 == 1 and om_v) ^ (beta % 2 == 1 and om_u))
        return -1 if e else 1
    s = -1 if (alpha % 2 == 1 and beta % 2 == 1 and ((p - 1) // 2) % 2 == 1) else 1
    if beta % 2 == 1:
        s *= legendre(u, p)
    if alpha % 2 == 1:
        s *= legendre(v, p)
    return s


def sq_class(d: int, p: int) -> tuple[int, int]:
    """The square class of `d` in `ℚ_p^×` (mirror of `GaiMua.Attack.sqClass`)."""
    v, u = split(p, d)
    return v % 2, (u % 8 if p == 2 else legendre(u, p))


def hasse(f: tuple[int, ...], p: int) -> int:
    """`∏_{i<j} (aᵢ, aⱼ)_p` (mirror of `GaiMua.Attack.hasse`)."""
    h = 1
    for i in range(len(f)):
        for j in range(i + 1, len(f)):
            h *= hilbert(f[i], f[j], p)
    return h


def disc(f: tuple[int, ...]) -> int:
    """The discriminant of a diagonal form: the product of its entries."""
    d = 1
    for x in f:
        d *= x
    return d


def local_data(f: tuple[int, ...], primes: Iterable[int]) -> tuple[Any, ...]:
    """Rank, then discriminant square class and Hasse invariant at every listed prime."""
    return (len(f), *((sq_class(disc(f), p), hasse(f, p)) for p in primes))


def signature(f: tuple[int, ...]) -> tuple[int, int]:
    """`(s₊, s₋)`."""
    return sum(1 for x in f if x > 0), sum(1 for x in f if x < 0)


@dataclass(slots=True)
class SearchResult:
    """What one search found: the certified pairs and the signature classes left undecided."""

    rank: int
    primes: list[int]
    entries: list[int]
    forms: int
    certified: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    refused: int = 0
    undecided_differences: list[int] = field(default_factory=list[int])


@dataclass(frozen=True, slots=True)
class Space:
    """The diagonal forms searched: their rank, the entries allowed, the primes whose local data are compared."""

    rank: int
    primes: list[int]
    entries: list[int]


def search(space: Space, call: Call, *, ledger: ObstructionLedger | None = None, per_class: int = 1) -> SearchResult:
    """All diagonal forms of the rank with entries in `entries`, grouped by local data at the primes.

    For every group holding two signatures, the first pair (up to `per_class` per difference of `s₋`) is sent to
    ring R1; only a pair the checker accepts is recorded.
    """
    rank, primes, entries = space.rank, space.primes, space.entries
    forms = list(combinations_with_replacement(sorted(entries), rank))
    res = SearchResult(rank, primes, entries, len(forms))
    groups: dict[tuple[Any, ...], dict[tuple[int, int], tuple[int, ...]]] = defaultdict(dict)
    for f in forms:
        groups[local_data(f, primes)].setdefault(signature(f), f)
    sent: dict[int, int] = defaultdict(int)
    for by_sig in groups.values():
        sigs = sorted(by_sig)
        for i, s in enumerate(sigs):
            for t in sigs[i + 1 :]:
                diff = abs(s[1] - t[1])
                if sent[diff] >= per_class:
                    continue
                req = {
                    "judgment": "local_invariant_obstruction",
                    "form": list(by_sig[s]),
                    "other": list(by_sig[t]),
                    "primes": primes,
                }
                rep = call("judge", req)
                ob = certify(req, rep)
                if isinstance(ob, CertifiedObstruction):
                    sent[diff] += 1
                    entry = {
                        "form": list(by_sig[s]),
                        "other": list(by_sig[t]),
                        "signatures": [list(s), list(t)],
                        "negative_difference": diff,
                        "obstruction": ob.digest,
                    }
                    if ledger is not None:
                        entry["event"] = ledger.admit(ob).event_id
                    res.certified.append(entry)
                else:
                    res.refused += 1
    res.undecided_differences = sorted(sent)
    return res


def kernel_local_data(call: Call, f: list[int], primes: list[int]) -> dict[str, Any]:
    """The local data the kernel computes for one form (`judge local_data`), for the mirror check."""
    rep = call("judge", {"judgment": "local_data", "form": f, "primes": primes})
    out = cast(dict[str, Any], rep.get("outcome") or {})
    return cast(dict[str, Any], out.get("value") or {})


def mirror_matches(call: Call, f: list[int], primes: list[int]) -> bool:
    """Whether the mirror's local data of `f` are the kernel's."""
    k = kernel_local_data(call, f, primes)
    mine = [
        {
            "prime": p,
            "rank": len(f),
            "disc_square_class": list(sq_class(disc(tuple(f)), p)),
            "hasse": hasse(tuple(f), p),
        }
        for p in primes
    ]
    return k.get("data") == mine and k.get("signature") == list(signature(tuple(f)))
