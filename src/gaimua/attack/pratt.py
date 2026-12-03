"""Pratt certificates and certified local-invariant requests (M5, D61, upgrades K1, K2, K4; ring R2).

The kernel's checker `GaiMua.Attack.certPrimes` accepts a list of entries `(p, a, [(q, e), …])`, each prime proved by
Lucas' theorem from primes proved earlier (`certPrimes_sound`). This module produces such certificates: it factors
`p − 1` exactly (`gaimua.discover.endworld.factor`, checked by multiplication), finds a witness `a`, and orders the
entries so that every factor comes first. Integers beyond the canonical bound `2⁵³` are sent as decimal strings
(K1); the kernel reads both forms (`JudgeAttack.intOf?`). Nothing here is trusted: the kernel re-checks every entry.
"""

from __future__ import annotations

from typing import Any

from gaimua.canon.jcs import MAX_SAFE

Entry = tuple[int, int, list[tuple[int, int]]]


def enc(n: int) -> int | str:
    """A JSON number inside the canonical range, a decimal string beyond it."""
    return n if abs(n) <= MAX_SAFE else str(n)


def _witness(p: int, qs: list[int]) -> int:
    for a in range(2, p):
        if pow(a, p - 1, p) == 1 and all(pow(a, (p - 1) // q, p) != 1 for q in qs):
            return a
    raise ValueError(f"no Lucas witness for {p} (not prime?)")


def certificate(primes: list[int]) -> list[Entry]:
    """A Pratt certificate proving every listed prime, dependencies first."""
    from gaimua.discover.endworld import factor, is_prime  # noqa: PLC0415

    done: dict[int, Entry] = {}
    order: list[int] = []

    def prove(p: int) -> None:
        if p in done:
            return
        if not is_prime(p):
            raise ValueError(f"{p} is not prime")
        if p == 2:
            done[2] = (2, 1, [])
            order.append(2)
            return
        fs = sorted(factor(p - 1).items())
        for q, _ in fs:
            prove(q)
        done[p] = (p, _witness(p, [q for q, _ in fs]), fs)
        order.append(p)

    for p in primes:
        prove(p)
    return [done[p] for p in order]


def cert_json(cert: list[Entry]) -> list[Any]:
    return [[enc(p), enc(a), [[enc(q), enc(e)] for q, e in fs]] for p, a, fs in cert]


def local_invariant_request(form: list[int], other: list[int], primes: list[int]) -> dict[str, Any]:
    """The request of `local_invariant_obstruction_cert`."""
    return {
        "judgment": "local_invariant_obstruction_cert",
        "form": [enc(x) for x in form],
        "other": [enc(x) for x in other],
        "primes": [enc(p) for p in primes],
        "certificate": cert_json(certificate(primes)),
    }


__all__ = ["cert_json", "certificate", "enc", "local_invariant_request"]
