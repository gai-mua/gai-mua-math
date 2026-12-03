"""L7 in the discovery loop through the kernel (`holonomy_class`, `monodromy_invariant`; M4-10, G3)."""

from __future__ import annotations

from collections.abc import Iterator
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest

from gaimua.discover.aha import AhaLedger
from gaimua.discover.monodromy import datum, run_monodromy, tensor_power
from gaimua.kernel_client import KernelConfig, KernelProcess
from gaimua.store.eventlog import EventLog

pytestmark = pytest.mark.lean

F = Fraction
MOBIUS = datum([0, 1, 2], [(0, 1, F(1)), (1, 2, F(1)), (2, 0, F(-1))])


@pytest.fixture(scope="module")
def k() -> Iterator[KernelProcess]:
    cfg = KernelConfig(call_timeout_s=900)
    if not cfg.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(cfg) as kp:
        yield kp


def caller(k: KernelProcess) -> Any:
    def call(m: str, p: dict[str, Any]) -> dict[str, Any]:
        return k.call(m, p).result

    return call


def outcome(k: KernelProcess, **p: Any) -> dict[str, Any]:
    return k.call("judge", p).result["outcome"]


@pytest.mark.requirement("GM-TGD-006")
def test_the_monodromy_invariant_closes_the_walk(k: KernelProcess, tmp_path: Path) -> None:
    call = caller(k)
    aha = AhaLedger(EventLog(tmp_path / "a.jsonl"), call)
    r = run_monodromy(call, aha, "L7/mobius", "mobius", MOBIUS)
    assert r.outcome == "Success", r.steps
    assert [s["step"] for s in r.steps] == ["class", "gate", "power"]
    assert r.steps[0]["order"] == 2
    assert r.aha
    # a loop through two charts with holonomy -1: the square closes it
    loop = run_monodromy(call, aha, "L7/loop2", "loop2", datum([0, 1], [(0, 1, F(1)), (1, 0, F(-1))]))
    assert loop.outcome == "Success"
    assert loop.steps[0]["order"] == 2
    # infinite order within the bound: the obstruction stays open
    two = run_monodromy(call, aha, "L7/two", "two", datum([0, 1, 2], [(0, 1, F(1)), (1, 2, F(1)), (2, 0, F(2))]))
    assert two.outcome.startswith("open"), two.steps


@pytest.mark.requirement("GM-TGD-006")
def test_controls(k: KernelProcess, tmp_path: Path) -> None:
    call = caller(k)
    aha = AhaLedger(EventLog(tmp_path / "a.jsonl"), call)
    trivial = run_monodromy(call, aha, "L7/trivial", "trivial", tensor_power(MOBIUS, 2))
    assert trivial.outcome == "effective"
    assert trivial.steps[-1] == {"step": "gate", "refused": "F-TGD-GENERATION-UNCERTIFIED"}
    # a datum that is not the tensor power is refused, and an odd power does not close the walk
    wrong = outcome(k, judgment="monodromy_invariant", datum=MOBIUS, power=MOBIUS, n=2)
    assert wrong["code"] == "F-DSC-FORMATION-FAILED"
    odd = outcome(k, judgment="monodromy_invariant", datum=MOBIUS, power=tensor_power(MOBIUS, 3), n=3)
    assert odd["code"] == "F-DSC-GLOBAL-WITHOUT-EFFECTIVITY"
