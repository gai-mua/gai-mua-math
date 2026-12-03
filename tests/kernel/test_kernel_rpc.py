"""The M0 acceptance case "one RPC round trip carrying the kernel consistency hash", and the negative controls of
`check`: each forgery must be refused with its failure code, and nothing is concluded from it."""

from __future__ import annotations

from collections.abc import Iterator
from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelConfig, KernelPool, KernelProcess, KernelReply
from gaimua.kernel_client.process import request_digest

pytestmark = pytest.mark.lean

CONFIG = KernelConfig()
if not CONFIG.executable.is_file():
    pytest.skip("gaimua-kernel is not built", allow_module_level=True)

BUDGET = 400000


@pytest.fixture(scope="module")
def kernel() -> Iterator[KernelProcess]:
    with KernelProcess(CONFIG) as k:
        yield k


def check(k: KernelProcess, statement: str, proof: str, **extra: Any) -> KernelReply:
    params: dict[str, Any] = {"statement": statement, "proof": proof, "heartbeats": BUDGET, **extra}
    return k.call("check", params)


def rejected(r: KernelReply, code: str) -> None:
    assert isinstance(r.outcome, outcome.Rejection), r.outcome
    assert r.outcome.code == code, r.outcome
    assert r.result["holds_on"]["site"] == "none"


@pytest.mark.requirement("GM-TRE-049", "GM-ART-049")
def test_info_round_trip(kernel: KernelProcess) -> None:
    info = kernel.info
    assert info["protocol"] == "gaimua-kernel/1"
    assert info["admitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
    assert info["kernel"]["lean_version"] == "4.36.0-rc2"
    assert len(info["kernel"]["executable_sha256"]) == 64
    assert info["library"]["constants"] > 100000
    assert len(kernel.consistency_hash) == 64
    r = kernel.call("info")
    assert r.consistency_hash == kernel.consistency_hash
    assert r.request_digest == request_digest({"id": 2, "jsonrpc": "2.0", "method": "info"})


@pytest.mark.requirement("GM-TRE-049", "GM-FML-024")
def test_check_success_carries_every_field(kernel: KernelProcess) -> None:
    r = check(kernel, "∀ n : Nat, n + 0 = n", "fun n => rfl")
    assert isinstance(r.outcome, outcome.Success), r.outcome
    j = r.result["judgments"]
    assert j["kernel_acceptance"] == "Accepted"
    assert j["axiom_closure"] == {"axioms": [], "complete": True, "state": "Approved"}
    assert {j["same_code_replay"], j["independent_replay"], j["authenticity"]} == {"NotRun"}
    assert r.result["world"]["id"] == "gaimua-kernel/pinned-environment"
    assert r.result["licence"]["grade"] == "S0"
    assert r.result["holds_on"]["site"] == "global"
    assert r.consistency_hash == kernel.consistency_hash


def test_check_with_mathlib_tactic_and_admitted_axioms(kernel: KernelProcess) -> None:
    r = check(kernel, "∀ a b : Nat, a + b = b + a", "by intro a b; omega")
    assert isinstance(r.outcome, outcome.Success), r.outcome
    r = check(kernel, "∀ p : Prop, p ∨ ¬p", "fun p => Classical.em p")
    assert isinstance(r.outcome, outcome.Success), r.outcome
    assert "Classical.choice" in r.result["judgments"]["axiom_closure"]["axioms"]


@pytest.mark.requirement("GM-FML-072")
def test_sorry_refused(kernel: KernelProcess) -> None:
    rejected(check(kernel, "1 = 2", "by sorry"), "F-AXM-ADMITTED-STEP")


@pytest.mark.requirement("GM-KER-023")
def test_target_fidelity_up_to_auxiliary_proofs(kernel: KernelProcess) -> None:
    # the statement, elaborated as a definition, has the proof inside the real literal 2 abstracted into an auxiliary
    # theorem; the checked theorem's type keeps it inline: the same proposition, accepted (M2.6, D36)
    for stmt, proof in (("(2 : ℝ) ≤ 2", "le_rfl"), ("(3 : ℚ) / 2 < 2", "by norm_num")):
        r = check(kernel, stmt, proof)
        assert isinstance(r.outcome, outcome.Success), (stmt, r.outcome)


@pytest.mark.requirement("GM-KER-023")
def test_target_drift_refused(kernel: KernelProcess) -> None:
    # each `sorry` elaborates to a distinct term: the checked theorem's type is not the recorded statement
    rejected(check(kernel, "(sorry : Prop)", "sorry"), "F-PRF-TARGET-DRIFT")


@pytest.mark.requirement("GM-FML-072")
def test_native_decide_refused(kernel: KernelProcess) -> None:
    rejected(check(kernel, "2 ^ 20 = 1048576", "by native_decide"), "F-AXM-NATIVE-EVALUATION")


def test_false_proof_is_an_elaboration_failure_not_a_refutation(kernel: KernelProcess) -> None:
    r = check(kernel, "1 = 2", "rfl")
    rejected(r, "F-KRN-ELABORATION-FAILED")
    assert not isinstance(r.outcome, outcome.Counterexample)


def test_command_injection_refused(kernel: KernelProcess) -> None:
    stmt = "True := trivial\naxiom bad : False\ntheorem t : True"
    rejected(check(kernel, stmt, "trivial"), "F-KFC-UNPARSED-DECLARED")
    rejected(check(kernel, "True", "trivial\naxiom bad : False"), "F-KFC-UNPARSED-DECLARED")
    r = check(kernel, "True -- a line comment cannot swallow the closing parenthesis", "trivial")
    assert isinstance(r.outcome, outcome.Success), r.outcome


@pytest.mark.requirement("GM-FML-072")
def test_budget_required_and_enforced(kernel: KernelProcess) -> None:
    r = kernel.call("check", {"statement": "True", "proof": "trivial"})
    rejected(r, "F-AXM-BUDGET-ABSENT")
    r = kernel.call("check", {"statement": "True", "proof": "trivial", "heartbeats": 0})
    rejected(r, "F-AXM-BUDGET-ABSENT")
    heavy = "(List.range 2000).foldl (· + ·) 0 = 1999000"
    r = kernel.call("check", {"statement": heavy, "proof": "by decide", "heartbeats": 1})
    assert isinstance(r.outcome, outcome.Timeout), r.outcome


def test_errors_of_the_protocol(kernel: KernelProcess) -> None:
    r = kernel.call("layer", {})
    assert isinstance(r.outcome, outcome.InternalFailure)
    assert "-32601" in r.outcome.detail
    r = kernel.call("no-such-method", {})
    assert isinstance(r.outcome, outcome.InternalFailure)


@pytest.mark.requirement("GM-ART-018")
def test_two_processes_agree_byte_for_byte(kernel: KernelProcess) -> None:
    with KernelProcess(CONFIG) as other:
        assert other.consistency_hash == kernel.consistency_hash
        a = check(kernel, "∀ n : Nat, 0 + n = n", "fun n => Nat.zero_add n")
        b = check(other, "∀ n : Nat, 0 + n = n", "fun n => Nat.zero_add n")
        strip = ("request_digest",)
        assert {k: v for k, v in a.result.items() if k not in strip} == {
            k: v for k, v in b.result.items() if k not in strip
        }


def test_pool_runs_in_parallel_and_agrees() -> None:
    stmts = [f"{i} + {i} = {2 * i}" for i in range(6)]
    with KernelPool(2, CONFIG) as pool:
        replies = pool.map("check", [{"statement": s, "proof": "rfl", "heartbeats": BUDGET} for s in stmts])
    assert all(isinstance(r.outcome, outcome.Success) for r in replies)
    assert len({r.consistency_hash for r in replies}) == 1


def test_wall_clock_timeout_kills_and_restarts() -> None:
    slow = KernelConfig(call_timeout_s=0.05)
    with KernelProcess(slow) as k:
        before = k.restarts
        r = k.call("check", {"statement": "True", "proof": "trivial", "heartbeats": BUDGET})
        assert isinstance(r.outcome, outcome.Timeout | outcome.Success)
        if isinstance(r.outcome, outcome.Timeout):
            assert k.restarts == before + 1


def test_judgment_names_unique(kernel: KernelProcess) -> None:
    """Every judgment name routes to exactly one judgment: no router shadows another."""
    names = kernel.info["judgments"]
    assert len(names) == len(set(names)), sorted({n for n in names if names.count(n) > 1})
