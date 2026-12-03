"""M2.6-6, the method calculus (E10): the literature interface, the retrieval scope, the statement freeze.

A conclusion that uses a literature input is a theorem `Lit key P → Q`; `method.closure` checks it and reports what
is proved (the kernel's replay, the admitted axioms) and what is assumed (each input with its source and status).
"""

from __future__ import annotations

from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess
from gaimua.method.freeze import drift

pytestmark = pytest.mark.lean

C = "GaiMua.Method.Conditional"
BOUND = f"(5 + 1 - ({C}.pointCount : ℤ)) ^ 2 ≤ 4 * (1 * 5) * 1"
HB = 400000


def closure(kernel: KernelProcess, statement: str, proof: str) -> outcome.Outcome:
    return kernel.call("method.closure", {"statement": statement, "proof": proof, "heartbeats": HB}).outcome


@pytest.mark.requirement("GM-MCL-020", "GM-MCL-021")
def test_conditional_conclusion_reports_its_input(kernel: KernelProcess) -> None:
    stmt = f'GaiMua.Method.Lit "CastelnuovoSeveri" (GaiMua.Method.Positivity.c0 {C}.weilInst) → {BOUND}'
    o = closure(kernel, stmt, f"{C}.weil_F5")
    assert isinstance(o, outcome.Success), o
    (lit,) = o.value["assumed"]
    assert (lit["key"], lit["status"]) == ("CastelnuovoSeveri", "published")
    assert lit["source"]
    assert o.value["status"] == "E-conditional"
    assert set(o.value["proved"]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}


@pytest.mark.requirement("GM-MCL-021")
def test_unconditional_conclusion(kernel: KernelProcess) -> None:
    o = closure(kernel, BOUND, f"{C}.weil_F5_unconditional")
    assert isinstance(o, outcome.Success), o
    assert (o.value["assumed"], o.value["status"]) == ([], "E")


@pytest.mark.requirement("GM-MCL-021")
def test_external_claim_capped(kernel: KernelProcess) -> None:
    o = closure(kernel, 'GaiMua.Method.Lit "AlpogeGRH" True → True', "fun _ => trivial")
    assert isinstance(o, outcome.Success), o
    assert o.value["status"] == "C"
    assert o.value["assumed"][0]["status"] == "Q"


@pytest.mark.requirement("GM-MCL-020")
def test_unregistered_input_refused(kernel: KernelProcess) -> None:
    o = closure(kernel, 'GaiMua.Method.Lit "NoSuchTheorem" True → True', "fun _ => trivial")
    assert isinstance(o, outcome.Rejection), o
    assert o.code == "F-MCL-LITERATURE-UNREGISTERED"


@pytest.mark.requirement("GM-MCL-020")
def test_literature_never_proves_by_itself(kernel: KernelProcess) -> None:
    # without the hypothesis the conditional theorem does not prove the bound: the input is not assumed globally
    o = closure(kernel, BOUND, f"{C}.weil_F5 ⟨sorry⟩")
    assert isinstance(o, outcome.Rejection), o
    assert o.code == "F-AXM-ADMITTED-STEP"


@pytest.mark.requirement("GM-MCL-022")
def test_retrieval_scope(kernel: KernelProcess) -> None:
    v = kernel.judge(
        "proof_search",
        statement="∀ a b : ℕ, a + b = b + a",
        tactics=["simp_premises"],
        premises=["add_comm", "Nat.add_comm", "GaiMua.Method.Instances.cauchy_schwarz", "_private.x"],
        skeleton="positivity.binary-form",
        world="real-finite-sums",
        budget=1,
        heartbeats=HB,
    )
    assert isinstance(v, outcome.Success), v
    (excluded,) = [x for x in v.value["search_trace"] if x.startswith("excluded by the retrieval scope")]
    assert "GaiMua.Method.Instances.cauchy_schwarz" in excluded  # allowed namespace, blocked name
    assert "_private.x" in excluded  # outside every allowed namespace
    assert "Nat.add_comm" in excluded
    (cand,) = v.value["candidates"]
    assert cand["candidate"]["proof"] == "by simp [add_comm]"  # only the premise in scope


def entry(h: str) -> dict[str, Any]:
    return {"module": "GaiMua.Core.Method.X", "requirements": ["GM-MCL-001"], "statement_sha256": h}


@pytest.mark.requirement("GM-MCL-023")
def test_statement_drift_detected() -> None:
    assert drift({"t": entry("1")}, {"t": entry("1")}) == []
    assert drift({"t": entry("1")}, {"t": entry("2")}) == ["F-MCL-STATEMENT-DRIFT: the statement of t changed"]
    assert drift({"t": entry("1")}, {}) == ["F-MCL-STATEMENT-DRIFT: t is frozen but no longer exists"]
    assert drift({}, {"t": entry("1")}) == ["F-MCL-STATEMENT-DRIFT: t is not frozen"]
    assert "F-MCL-STATEMENT-DRIFT: t has no statement digest in the audit" in drift({"t": entry("1")}, {"t": entry("")})
