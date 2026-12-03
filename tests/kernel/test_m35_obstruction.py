"""M3.5-4: the certified obstructions through the kernel, and the ledger that takes only them.

The span obstruction is the finite shape of Lefschetz's conjecture B (is an operator a combination of the known
correspondences?); the local-invariant obstruction is the finite shape of the Hodge-type conjecture in characteristic
p (do local data decide a signature?). Each route is judged by a checker of ring R1 with a proved soundness theorem.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest

from gaimua.attack.obstruction import (
    CertifiedObstruction,
    Diagnostic,
    ObstructionLedger,
    ObstructionRefusal,
    certify,
    diagnostics_of,
)
from gaimua.kernel_client import KernelProcess
from gaimua.store.eventlog import EventLog


def judge(kernel: KernelProcess, **p: Any) -> tuple[dict[str, Any], dict[str, Any]]:
    req = {"judgment": p.pop("judgment"), **p}
    return req, kernel.call("judge", req).result


@pytest.mark.lean
@pytest.mark.requirement("GM-PRP-006")
def test_span_obstruction_names_the_missing_generator(kernel: KernelProcess) -> None:
    req, rep = judge(kernel, judgment="span_obstruction", generators=[[1, 0, 0], [0, 1, 0]], target=[0, 0, 1])
    v = rep["outcome"]["value"]
    assert v["class"] == "span-obstruction"
    w = v["dual_certificate"]
    assert w[2] != [0, 1]
    ob = certify(req, rep)
    assert isinstance(ob, CertifiedObstruction)
    assert ob.theorem == "GaiMua.Attack.span_sound"


@pytest.mark.lean
@pytest.mark.requirement("GM-PRP-006")
def test_a_target_in_the_span_is_no_obstruction(kernel: KernelProcess) -> None:
    req, rep = judge(kernel, judgment="span_obstruction", generators=[[1, 0, 0], [0, 1, 0]], target=[2, 3, 0])
    v = rep["outcome"]["value"]
    assert v["class"] == "in-span"
    assert certify(req, rep) is None


@pytest.mark.lean
@pytest.mark.requirement("GM-PRP-006")
def test_malformed_span_request_is_refused(kernel: KernelProcess) -> None:
    _, rep = judge(kernel, judgment="span_obstruction", generators=[[1, 0]], target=[0, 0, 1])
    assert rep["outcome"]["tag"] == "Rejection"
    assert rep["outcome"]["code"] == "F-PRP-OBSTRUCTION-MALFORMED"


@pytest.mark.lean
@pytest.mark.requirement("GM-PRP-007")
def test_local_invariants_at_odd_primes_do_not_decide_the_signature(kernel: KernelProcess) -> None:
    req, rep = judge(kernel, judgment="local_invariant_obstruction", form=[1, 1], other=[-1, -1], primes=[3, 5, 7])
    v = rep["outcome"]["value"]
    assert v["class"] == "local-invariant-obstruction"
    assert v["data"]["signatures"] == [[2, 0], [0, 2]]
    assert isinstance(certify(req, rep), CertifiedObstruction)


@pytest.mark.lean
@pytest.mark.requirement("GM-PRP-007")
def test_the_prime_two_separates_them(kernel: KernelProcess) -> None:
    _, rep = judge(kernel, judgment="local_invariant_obstruction", form=[1, 1], other=[-1, -1], primes=[2, 3, 5])
    assert rep["outcome"]["tag"] == "Rejection"
    assert rep["outcome"]["code"] == "F-PRP-OBSTRUCTION-REFUSED"


@pytest.mark.lean
@pytest.mark.requirement("GM-PRP-007")
def test_a_composite_prime_is_refused(kernel: KernelProcess) -> None:
    _, rep = judge(kernel, judgment="local_invariant_obstruction", form=[1, 1], other=[-1, -1], primes=[9])
    assert rep["outcome"]["code"] == "F-PRP-OBSTRUCTION-REFUSED"


@pytest.mark.lean
@pytest.mark.requirement("GM-PRP-005")
def test_the_ledger_takes_certified_obstructions_only(kernel: KernelProcess, tmp_path: Path) -> None:
    req, rep = judge(kernel, judgment="span_obstruction", generators=[[1, 0]], target=[0, 1])
    ob = certify(req, rep)
    assert ob is not None
    ledger = ObstructionLedger(EventLog(tmp_path / "obstructions.jsonl"))
    first = ledger.admit(ob)
    again = ledger.admit(ob)
    assert again.duplicate
    assert again.event_id == first.event_id
    diag = diagnostics_of([{"prefix": ["linarith"], "result": {"step": "Failed", "errors": ["linarith failed"]}}])[0]
    assert isinstance(diag, Diagnostic)
    with pytest.raises(ObstructionRefusal):
        ledger.admit(diag)
    with pytest.raises(ObstructionRefusal):
        ledger.admit(rep)
    assert len(ledger.log) == 1
