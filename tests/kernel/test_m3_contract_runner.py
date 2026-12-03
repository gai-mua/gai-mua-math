"""M3-7, Chapter 56: the contract runner over every bound contract (T-ALG-012, T-ALG-013, T-ALG-016, T-ALG-018,
T-ALG-019) and the proof-receipt audit (T-KFC-007).

The runner (`gaimua.contracts.runner`) executes the five controls of each of the bound contracts; the kernel decides
the suite, the verdicts and the rendering. A bound contract is validated only when all five controls behaved as the
contract requires; a contract with a declared absent binding is out of scope.
"""

from __future__ import annotations

import json
from typing import Any

import pytest

from gaimua import outcome
from gaimua.contracts import runner
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean


@pytest.fixture(scope="module")
def report(kernel: KernelProcess) -> dict[str, Any]:
    return runner.run(kernel)


def bound_ids() -> set[str]:
    return {c["id"] for c in json.loads(runner.CONTROLS.read_text(encoding="utf-8"))["controls"]}


@pytest.mark.requirement("GM-ALG-015", "GM-ALG-022")
def test_t_alg_012_019(report: dict[str, Any]) -> None:
    failed = [(c["id"], k) for c in report["controls"] for k in ("positive", "negative", "boundary") if not c[k]]
    assert failed == [], failed
    assert report["suite"] == "accepted"
    assert all(c["negative_claim"] for c in report["controls"])


@pytest.mark.requirement("GM-ALG-016")
def test_t_alg_013(report: dict[str, Any]) -> None:
    failed = [c["id"] for c in report["controls"] if not (c["envelope"] and c["provenance"])]
    assert failed == [], failed


@pytest.mark.requirement("GM-ALG-019")
def test_t_alg_016(kernel: KernelProcess, report: dict[str, Any]) -> None:
    verdicts = {v["id"]: v["verdict"] for v in report["verdicts"]}
    assert len(verdicts) == 126
    bound = bound_ids()
    assert {i for i, v in verdicts.items() if v == "validated"} == bound
    assert {v for i, v in verdicts.items() if i not in bound} == {"out_of_scope"}
    for reading in ("equivalence", "proof_discovery", "admission"):
        o = kernel.judge("contract_reading", reading=reading)
        assert isinstance(o, outcome.Rejection)
        assert o.code == "F-ALG-VERDICT-INFLATED"
    # a suite missing one contract's controls, or with an envelope left untested, is refused
    short = report["controls"][1:]
    prohibited = [{"id": c["id"], "conclusion": c["negative_claim"]} for c in report["controls"]]
    o = kernel.judge("contract_suite", prohibited=prohibited, controls=short)
    assert isinstance(o, outcome.Rejection)
    assert o.code == "F-ALG-NEGATIVE-CONTROL-ABSENT"
    untested = [c | {"envelope": False} if i == 0 else c for i, c in enumerate(report["controls"])]
    o = kernel.judge("contract_suite", prohibited=prohibited, controls=untested)
    assert isinstance(o, outcome.Rejection)
    assert o.code == "F-ALG-ENVELOPE-UNTESTED"


@pytest.mark.requirement("GM-ALG-021")
def test_t_alg_018(report: dict[str, Any]) -> None:
    # Since the backfill (BACKFILL BF-048, D94) Part VII renders the class of every ALG-C contract as the frozen
    # ledger gives it ("certificate"): every field of every contract reproduces the ledger.
    ledger = json.loads(runner.LEDGER.read_text(encoding="utf-8"))["algorithms"]
    mismatched = {r["id"]: r["detail"] for r in report["rendering"] if not r["matches"]}
    assert mismatched == {}
    rendered = runner.rendered_contracts()
    for r in ledger:
        assert rendered[r["id"]] == runner.ledger_fields(r)


@pytest.mark.requirement("GM-ALG-029")
def test_t_kfc_007(kernel: KernelProcess) -> None:
    same = kernel.judge("receipt_audit", producer_implementation="kernel@lean", auditor_implementation="kernel@lean")
    assert isinstance(same, outcome.Rejection)
    assert same.code == "F-KFC-SELF-REPLAY"
    o = kernel.judge(
        "receipt_audit", producer_implementation="kernel@lean", auditor_implementation="replay@independent"
    )
    assert isinstance(o, outcome.Success)
