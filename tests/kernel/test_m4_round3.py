"""M4-8 through the kernel: the judgments of the ladder's round 3 (`kummer_class`, `twist_algebra`, `path_count`,
`real_invariant`, `curve_count`) and the runs that use them."""

from __future__ import annotations

from collections.abc import Iterator
from pathlib import Path
from typing import Any

import pytest

from gaimua.discover import round3
from gaimua.discover.adjoin import run_twist
from gaimua.discover.aha import AhaLedger
from gaimua.kernel_client import KernelConfig, KernelProcess
from gaimua.store.eventlog import EventLog

pytestmark = pytest.mark.lean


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
def test_r2_the_twist_of_a_kummer_class(k: KernelProcess, tmp_path: Path) -> None:
    call = caller(k)
    aha = AhaLedger(EventLog(tmp_path / "a.jsonl"), call)
    r = run_twist(call, aha, "t/7/3", 7, 3)
    assert r.outcome == "Success", r.steps
    assert [s["step"] for s in r.steps] == ["class", "gate", "etale", "roots"]
    assert r.aha
    split = run_twist(call, aha, "t/7/2", 7, 2)
    assert split.outcome == "split"
    assert split.steps[-1] == {"step": "gate", "refused": "F-TGD-GENERATION-UNCERTIFIED"}
    wrong = outcome(k, judgment="twist_algebra", algebra=round3.poly_algebra(7, [4, 0]), t=[0, 1], d=2)
    assert wrong["code"] == "F-ETL-FIBRE-UNVERIFIED"  # t^2 = 3 is not a root of x^2 = 2


@pytest.mark.requirement("GM-TGD-009")
def test_r8_counts_are_the_kernels(k: KernelProcess) -> None:
    size, seq = round3.counts(caller(k), 13, [1, 2, 3, 4])
    assert size == 6
    assert seq == [72, -36, 252, -360]  # 36 * (2, -1, 7, -10)
    assert outcome(k, judgment="path_count", q=13, n=13, set="residues")["code"] == "F-GAT-EVIDENCE-ABSENT"


@pytest.mark.requirement("GM-TGD-004")
def test_r7_the_real_invariant(k: KernelProcess) -> None:
    v = outcome(k, judgment="real_invariant", form=[2, 2, 2, 2], other=[-1, -1, -1, -1], modulus=8)["value"]
    assert v["separates"]
    w = outcome(k, judgment="real_invariant", form=[2, 2, 2, 2], other=[-1, -1, -1, -1], modulus=4)["value"]
    assert not w["separates"]


@pytest.mark.requirement("GM-TGD-006")
def test_k3_counts_over_a_field_the_engine_wrote(k: KernelProcess) -> None:
    call = caller(k)
    f25 = round3.field_of(call, 5, 2)
    assert f25 is not None
    v = outcome(k, judgment="curve_count", algebra=f25, a=[1, 0], b=[0, 0])["value"]
    assert v["points"] == 32  # s_1 = 2 over F_5, s_2 = s_1^2 - 2*5 = -6, N_2 = 25 + 1 + 6
    ring = round3.poly_algebra(5, [4, 0])  # x^2 - 1 splits: not a field
    assert outcome(k, judgment="curve_count", algebra=ring, a=[1, 0], b=[0, 0])["code"] == "F-ETL-FIBRE-UNVERIFIED"
