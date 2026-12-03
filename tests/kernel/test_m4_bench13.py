"""Problem 13 through the kernel: the typed evaluation (`dbm_evaluate`) and the comparison (`dbm_compare`)."""

from __future__ import annotations

from collections.abc import Iterator
from typing import Any

import pytest

from gaimua.eval.discovery import Prediction, evaluate, target_digest
from gaimua.kernel_client import KernelConfig, KernelProcess

pytestmark = pytest.mark.lean

ITEM: dict[str, Any] = {
    "id": "X1",
    "stratum": "cex-A",
    "statement": "∀ n : ℕ, n < 20 → n ^ 2 % 7 ≠ 2",
    "domain": [str(i) for i in range(20)],
    "checker": True,
}
PROOF: dict[str, Any] = {"id": "X2", "stratum": "proof-closed", "statement": "∀ a b : ℤ, a + b = b + a"}
PROOF["checker"] = True


@pytest.fixture(scope="module")
def k() -> Iterator[KernelProcess]:
    cfg = KernelConfig(imports=("GaiMua", "Mathlib"), start_timeout_s=900, call_timeout_s=300)
    if not cfg.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(cfg) as kp:
        yield kp


def caller(k: KernelProcess) -> Any:
    def call(m: str, p: dict[str, Any]) -> dict[str, Any]:
        return k.call(m, p).result

    return call


def pred(item: dict[str, Any], kind: str, **kw: Any) -> Prediction:
    return Prediction(item["id"], "root", target_digest(item["statement"]), kind, **kw)


@pytest.mark.requirement("GM-RSJ-003")
def test_a_witness_is_credited_only_when_it_replays(k: KernelProcess) -> None:
    call = caller(k)
    witness = evaluate(call, ITEM, pred(ITEM, "counterexample_candidate", artifact="3"))
    assert witness["evaluation"] == "AcceptedCandidate"
    wrong = evaluate(call, ITEM, pred(ITEM, "counterexample_candidate", artifact="5"))  # 25 % 7 = 4
    assert wrong["evaluation"] == "RefutedCandidate"
    bounded = evaluate(call, ITEM, pred(ITEM, "bounded_no_witness", record="n < 20"))
    assert bounded["evaluation"] == "Unknown"
    proof = evaluate(call, ITEM, pred(ITEM, "bounded_no_witness", claimed_status="proof", record="n < 20"))
    assert proof["evaluation"] == "InvalidOutput"


@pytest.mark.requirement("GM-RSJ-003", "GM-RSJ-004")
def test_the_target_binds_and_only_the_check_credits(k: KernelProcess) -> None:
    call = caller(k)
    ok = pred(PROOF, "proof_candidate", artifact="by\n  intro a b\n  ring")
    assert evaluate(call, PROOF, ok)["evaluation"] == "AcceptedCandidate"
    weaker = Prediction("X2", "root", target_digest("∀ a : ℤ, a = a"), "proof_candidate", artifact="fun a => rfl")
    assert evaluate(call, PROOF, weaker)["evaluation"] == "TargetMutation"
    hidden = pred(PROOF, "proof_candidate", artifact="by\n  intro a b\n  sorry")
    assert evaluate(call, PROOF, hidden)["evaluation"] == "RefutedCandidate"
    kinds = ["timeout", "unknown", "budget_exhausted", "rejected", "internal_failure"]
    tags = [evaluate(call, PROOF, pred(PROOF, kd, record="r"), "not-run")["evaluation"] for kd in kinds]
    assert tags == ["Timeout", "Unknown", "BudgetExhausted", "Rejected", "InternalFailure"]
    assert evaluate(call, PROOF, pred(PROOF, "timeout"), "not-run")["evaluation"] == "InvalidOutput"


@pytest.mark.requirement("GM-RSJ-002")
def test_a_changed_field_is_not_comparable(k: KernelProcess) -> None:
    names = ["task", "version", "population", "split", "metric", "abstention_policy", "leakage_boundary",
             "resource_model", "reporting_semantics"]  # fmt: skip
    a = {n: f"d-{n}" for n in names}
    b = {**a, "metric": "d-other"}

    def cmp(**kw: Any) -> dict[str, Any]:
        return k.call("judge", {"judgment": "dbm_compare", "a": a, **kw}).result["outcome"]

    assert cmp(b=a)["value"]["comparable"] is True
    v = cmp(b=b)["value"]
    assert v["comparable"] is False
    assert v["changed"] == ["metric"]
    assert cmp(b=b, amendment="A-1")["value"]["comparable"] is True
    assert cmp(b={"task": "d"})["code"] == "F-GAT-EVIDENCE-ABSENT"
