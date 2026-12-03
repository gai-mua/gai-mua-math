"""M3.5 §6: the two task families aimed at M5, run through the kernel.

LT-C (Lefschetz, the geometric summit): on Pᵈ the operator L and the diagonal do not span the Lefschetz inverse;
the span route certifies it, composition does not help, and the exterior products of the algebraic classes hᵃ × hᵇ
(the algebraic Künneth components) do — the known reason B holds for Pᵈ, recovered by the engine's rounds.

LT-Q (Hodge type, the arithmetic summit): the local data of diagonal forms at a set of primes do not decide the
signature; the search finds certified pairs. The Python mirror of the local data agrees with the kernel's.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest

from gaimua.attack import lefschetz, localinv
from gaimua.attack.obstruction import ObstructionLedger
from gaimua.kernel_client import KernelProcess
from gaimua.store.eventlog import EventLog


def caller(kernel: KernelProcess) -> Any:
    def call(method: str, params: dict[str, Any]) -> dict[str, Any]:
        return kernel.call(method, params).result

    return call


@pytest.mark.lean
@pytest.mark.requirement("GM-PRP-006")
@pytest.mark.parametrize("d", [2, 3, 4])
def test_lefschetz_rounds_on_projective_space(kernel: KernelProcess, tmp_path: Path, d: int) -> None:
    world, target = lefschetz.projective_space(d)
    ledger = ObstructionLedger(EventLog(tmp_path / "ob.jsonl"))
    camp = lefschetz.run(world, target, caller(kernel), ledger)
    assert camp.outcome == "in-span"
    first = camp.rounds[0]
    assert first.verdict == "span-obstruction"
    assert first.obstruction
    assert "exterior product" in [r.remedy for r in camp.rounds]
    assert all("×" in c for c in camp.coefficients)
    assert len(ledger.log) == len(camp.rounds) - 1


@pytest.mark.lean
@pytest.mark.requirement("GM-PRP-007")
def test_local_data_mirror_agrees_with_the_kernel(kernel: KernelProcess) -> None:
    call = caller(kernel)
    for f in ([1, 1], [-1, -1], [1, 2, 3], [-3, 5, 7, 11], [2, -6, 10], [1, -1, -1, 3]):
        assert localinv.mirror_matches(call, f, [2, 3, 5, 7]), f


@pytest.mark.lean
@pytest.mark.requirement("GM-PRP-007")
def test_local_invariant_search_finds_certified_pairs(kernel: KernelProcess, tmp_path: Path) -> None:
    ledger = ObstructionLedger(EventLog(tmp_path / "ob.jsonl"))
    space = localinv.Space(rank=2, primes=[3, 5], entries=[-3, -1, 1, 3])
    res = localinv.search(space, caller(kernel), ledger=ledger)
    assert res.certified
    assert res.refused == 0
    for c in res.certified:
        assert c["signatures"][0] != c["signatures"][1]
    assert len(ledger.log) == len(res.certified)


@pytest.mark.lean
@pytest.mark.requirement("GM-PRP-007")
def test_with_all_primes_up_to_seven_rank_two_units_are_decided(kernel: KernelProcess) -> None:
    space = localinv.Space(rank=2, primes=[2, 3, 5, 7], entries=[-1, 1])
    res = localinv.search(space, caller(kernel))
    assert res.certified == []
