"""M3.5: the proposers and the local attack search, without a kernel (the kernel and ring R2 are replaced by fakes).

What is tested is the orchestration's contract: a proof counts only when the kernel's `check` accepts it, whatever
the proposer said (`[GM-FML-003]`); a tactic that failed on a renamed lemma is repaired with the resolved name; a
search tactic is written as what it found; the budget is fixed; the hosted backend sends nothing unless both
switches are on; the MCP server answers from the kernel only.
"""

from __future__ import annotations

import io
import json
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import pytest

from gaimua.api.mcp_server import TOOLS, McpServer, serve
from gaimua.attack.evaluation import Budget as EvalBudget
from gaimua.attack.evaluation import TierMixedError, make_run, render
from gaimua.attack.obstruction import ObstructionLedger, ObstructionRefusal, certify, diagnostics_of
from gaimua.attack.search import Budget, Engine, search
from gaimua.attack.tasks import GoalDriftError, LocalTask
from gaimua.proposers.hosted import HostedDisabledError, HostedProposer, HostedSettings, candidates_of, prompt_of
from gaimua.proposers.hybrid import CLOSERS, HybridProposer
from gaimua.proposers.local import StepProposer
from gaimua.proposers.protocol import (
    Lemma,
    ModelIdentity,
    ProposalRecord,
    ProposalRequest,
    Tactic,
    WholeProof,
    WorldExtension,
    sha256_text,
)
from gaimua.store.eventlog import EventLog

ID = ModelIdentity("local", "fake", "r", "w", "q")


def record(tactics: list[str]) -> ProposalRecord:
    cands = tuple(Tactic(t, -float(i)) for i, t in enumerate(tactics))
    return ProposalRecord(ID, {}, "p", "r", "", cands, 0.0, 0, 0)


@dataclass
class FakeModel:
    tactics: list[str]
    identity: ModelIdentity = ID
    calls: int = 0

    def propose(self, request: ProposalRequest) -> ProposalRecord:  # noqa: ARG002 (the protocol's signature)
        self.calls += 1
        return record(self.tactics)


@dataclass
class FakeLean:
    """Ring R2 and the kernel for one statement: each tactic maps to its step result; `accept` is what check takes."""

    steps: dict[str, dict[str, Any]]
    accept: set[str]
    resolved: dict[str, list[str]] = field(default_factory=dict[str, list[str]])
    checks: list[str] = field(default_factory=list[str])

    def step_many(self, _statement: str, prefixes: list[list[str]]) -> list[dict[str, Any]]:
        out = []
        for p in prefixes:
            last = p[-1]
            if last.startswith("intro") or last == "skip":
                out.append({"tag": "Success", "value": {"step": "Goals", "goals": ["⊢ P"]}})
            else:
                out.append(self.steps.get(last, {"tag": "Success", "value": {"step": "Failed", "errors": ["no"]}}))
        return out

    def check(self, _statement: str, proof: str) -> dict[str, Any]:
        self.checks.append(proof)
        return {"tag": "Success"} if proof in self.accept else {"tag": "Rejection", "code": "F-KRN-KERNEL-REJECTED"}

    def resolve(self, names: list[str]) -> dict[str, list[str]]:
        return {n: self.resolved.get(n, []) for n in names}

    def engine(self, proposer: Any, *, repair: bool = True) -> Engine:
        return Engine(proposer.propose, self.step_many, self.check, self.resolve if repair else None)


NOGOALS = {"tag": "Success", "value": {"step": "NoGoals"}}


@pytest.mark.requirement("GM-FML-003")
def test_a_proof_counts_only_when_the_kernel_accepts_it() -> None:
    lean = FakeLean({"simp": NOGOALS}, accept=set())
    att = search("P", lean.engine(FakeModel(["simp"])), Budget(expansions=3, kernel_calls=50, seconds=30, width=1))
    assert att.outcome != "Success"
    assert lean.checks == ["by\n  simp"]
    assert att.diagnostics[-1]["kernel_refused"]["tag"] == "Rejection"


@pytest.mark.requirement("GM-FML-003")
def test_accepted_proof_is_the_checked_text() -> None:
    lean = FakeLean({"simp": NOGOALS}, accept={"by\n  intro h\n  simp"})
    att = search("P", lean.engine(FakeModel(["simp"])), Budget(width=1), start=("intro h",))
    assert att.outcome == "Success"
    assert att.proof == "by\n  intro h\n  simp"
    assert att.check == {"tag": "Success"}


@pytest.mark.requirement("GM-PRP-004")
def test_a_renamed_lemma_is_repaired_with_the_resolved_name() -> None:
    unknown = {"tag": "Success", "value": {"step": "Failed", "errors": ["Unknown identifier `div_le_iff`"]}}
    lean = FakeLean(
        {"rw [div_le_iff hb]": unknown, "rw [div_le_iff₀ hb]": NOGOALS},
        accept={"by\n  rw [div_le_iff₀ hb]"},
        resolved={"div_le_iff": ["div_le_iff₀"]},
    )
    att = search("P", lean.engine(FakeModel(["rw [div_le_iff hb]"])), Budget(width=1))
    assert att.outcome == "Success"
    assert att.repairs == 1
    assert "div_le_iff₀" in att.proof


def test_without_a_resolver_nothing_is_repaired() -> None:
    unknown = {"tag": "Success", "value": {"step": "Failed", "errors": ["Unknown identifier `div_le_iff`"]}}
    lean = FakeLean(
        {"rw [div_le_iff hb]": unknown, "rw [div_le_iff₀ hb]": NOGOALS},
        accept={"by\n  rw [div_le_iff₀ hb]"},
        resolved={"div_le_iff": ["div_le_iff₀"]},
    )
    att = search("P", lean.engine(FakeModel(["rw [div_le_iff hb]"]), repair=False), Budget(expansions=2, width=1))
    assert att.outcome != "Success"
    assert att.repairs == 0


@pytest.mark.requirement("GM-PRP-004")
def test_a_search_tactic_is_written_as_what_it_found() -> None:
    found = {"tag": "Success", "value": {"step": "NoGoals", "suggestions": ["exact ZMod.pow_card a"]}}
    lean = FakeLean({"exact?": found}, accept={"by\n  exact ZMod.pow_card a"})
    att = search("P", lean.engine(FakeModel(["exact?"])), Budget(width=1))
    assert att.outcome == "Success"
    assert att.proof == "by\n  exact ZMod.pow_card a"


@pytest.mark.requirement("GM-PRP-008")
def test_the_budget_is_fixed() -> None:
    goals = {"tag": "Success", "value": {"step": "Goals", "goals": ["⊢ Q"]}}
    lean = FakeLean({"t": goals}, accept=set())
    model = FakeModel(["t"])
    att = search("P", lean.engine(model), Budget(expansions=50, kernel_calls=7, seconds=30, width=1))
    assert att.outcome in ("Timeout", "Unknown")
    assert att.kernel_calls <= 8


def test_a_statement_that_does_not_open_is_rejected() -> None:
    @dataclass
    class Bad(FakeLean):
        def step_many(self, _statement: str, prefixes: list[list[str]]) -> list[dict[str, Any]]:
            return [{"tag": "Rejection", "code": "F-KFC-UNPARSED-DECLARED"} for _ in prefixes]

    att = search("P", Bad({}, set()).engine(FakeModel(["simp"])), Budget())
    assert att.outcome == "Rejection"


@pytest.mark.requirement("GM-PRP-001")
def test_hybrid_puts_the_model_first_then_search_then_closers() -> None:
    hyb = HybridProposer(FakeModel(["nlinarith [sq_nonneg a]", "simp"]))
    rec = hyb.propose(ProposalRequest("t", "P", ("⊢ P",)))
    tactics = [c.tactic for c in rec.candidates if isinstance(c, Tactic)]
    assert tactics[:3] == ["nlinarith [sq_nonneg a]", "simp", "exact?"]
    assert tactics.count("simp") == 1
    assert set(CLOSERS) <= set(tactics)
    scores = [c.score for c in rec.candidates if isinstance(c, Tactic)]
    assert scores == sorted(scores, reverse=True)


@pytest.mark.requirement("GM-PRP-001")
def test_the_local_backend_connects_to_loopback_only() -> None:
    with pytest.raises(ValueError, match=r"127\.0\.0\.1"):
        StepProposer(ID, host="10.0.0.5")


@dataclass
class FakeMessage:
    content: list[Any]
    stop_reason: str = "end_turn"
    usage: Any = None


@dataclass
class FakeBlock:
    text: str
    type: str = "text"


class FakeStream:
    def __init__(self, message: FakeMessage, sent: list[dict[str, Any]], kwargs: dict[str, Any]) -> None:
        self.message = message
        sent.append(kwargs)

    def __enter__(self) -> FakeStream:
        return self

    def __exit__(self, *_: object) -> None:
        return None

    def get_final_message(self) -> FakeMessage:
        return self.message


@dataclass
class FakeClient:
    message: FakeMessage
    sent: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])

    @property
    def messages(self) -> FakeClient:
        return self

    def stream(self, **kwargs: Any) -> FakeStream:
        return FakeStream(self.message, self.sent, kwargs)


REPLY = json.dumps(
    {
        "candidates": [
            {"kind": "tactic", "text": "nlinarith [sq_nonneg (a - b)]", "statement": "", "rationale": ""},
            {"kind": "proof", "text": "by positivity", "statement": "", "rationale": ""},
            {"kind": "lemma", "text": "by ring", "statement": "a * b = b * a", "rationale": ""},
            {"kind": "world-extension", "text": "the graph of Frobenius", "statement": "", "rationale": "a new cycle"},
        ]
    }
)


@pytest.mark.requirement("GM-PRP-002")
def test_hosted_sends_nothing_unless_both_switches_are_on(monkeypatch: pytest.MonkeyPatch) -> None:
    client = FakeClient(FakeMessage([FakeBlock(REPLY)]))
    req = ProposalRequest("t", "P", ("⊢ P",), n=4)
    monkeypatch.delenv("GAIMUA_HOSTED", raising=False)
    with pytest.raises(HostedDisabledError):
        HostedProposer(HostedSettings(enabled=True, manifest_sha256="m"), client).propose(req)
    monkeypatch.setenv("GAIMUA_HOSTED", "1")
    with pytest.raises(HostedDisabledError):
        HostedProposer(HostedSettings(enabled=False, manifest_sha256="m"), client).propose(req)
    assert client.sent == []


@pytest.mark.requirement("GM-PRP-003")
def test_hosted_returns_typed_candidates_and_records_digests(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("GAIMUA_HOSTED", "1")
    client = FakeClient(FakeMessage([FakeBlock(REPLY)]))
    rec = HostedProposer(HostedSettings(enabled=True, manifest_sha256="m"), client).propose(
        ProposalRequest("t", "P", ("⊢ P",), premises=("sq_nonneg",), diagnostic="linarith failed", n=4)
    )
    kinds = [type(c) for c in rec.candidates]
    assert kinds == [Tactic, WholeProof, Lemma, WorldExtension]
    sent = client.sent[0]
    assert sent["thinking"] == {"type": "adaptive"}
    assert sent["output_config"]["effort"] == "max"
    assert sent["output_config"]["format"]["type"] == "json_schema"
    assert "api_key" not in sent
    assert "sq_nonneg" in sent["messages"][0]["content"]
    assert rec.extra["manifest_sha256"] == "m"
    assert len(rec.prompt_sha256) == 64
    assert rec.reply_sha256 == sha256_text(rec.reply)
    assert rec.reply == REPLY


@pytest.mark.requirement("GM-PRP-002")
def test_hosted_refusal_yields_no_candidate(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("GAIMUA_HOSTED", "1")
    client = FakeClient(FakeMessage([FakeBlock(REPLY)], stop_reason="refusal"))
    rec = HostedProposer(HostedSettings(enabled=True, manifest_sha256="m"), client).propose(
        ProposalRequest("t", "P", ("⊢ P",))
    )
    assert rec.candidates == ()
    assert rec.extra["stop_reason"] == "refusal"


def test_malformed_hosted_reply_yields_no_candidate() -> None:
    assert candidates_of("not json", 4) == ()
    assert candidates_of("[1, 2]", 4) == ()
    assert "Current goals" in prompt_of(ProposalRequest("t", "P", ()))


def kernel_reply(tag: str) -> dict[str, Any]:
    return {"outcome": {"tag": tag}, "kernel_consistency_hash": "h"}


def test_mcp_server_negotiates_lists_and_answers_from_the_kernel() -> None:
    calls: list[tuple[str, dict[str, Any]]] = []
    recorded: list[dict[str, Any]] = []

    def call(method: str, params: dict[str, Any]) -> dict[str, Any]:
        calls.append((method, params))
        return kernel_reply("Success" if params.get("proof") == "by simp" else "Rejection")

    srv = McpServer(call, recorded.append)
    init = srv.handle({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-06-18"}})
    assert init is not None
    assert init["result"]["protocolVersion"] == "2025-06-18"
    assert srv.handle({"jsonrpc": "2.0", "method": "notifications/initialized"}) is None
    names = [t["name"] for t in TOOLS]
    listed = srv.handle({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
    assert listed is not None
    assert [t["name"] for t in listed["result"]["tools"]] == names
    ok = srv.handle(
        {
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {"name": "lean_check", "arguments": {"statement": "P", "proof": "by simp"}},
        }
    )
    bad = srv.handle(
        {
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {"name": "lean_check", "arguments": {"statement": "P", "proof": "by sorry"}},
        }
    )
    assert ok is not None
    assert bad is not None
    assert ok["result"]["isError"] is False
    assert bad["result"]["isError"] is True
    assert calls[0][0] == "check"
    assert len(recorded) == 2
    assert len(recorded[0]["arguments_sha256"]) == 64
    unknown = srv.handle({"jsonrpc": "2.0", "id": 5, "method": "resources/write"})
    assert unknown is not None
    assert unknown["error"]["code"] == -32601


@pytest.mark.requirement("GM-PRP-001")
def test_mcp_server_exposes_no_write_or_sign_tool() -> None:
    names = {t["name"] for t in TOOLS}
    assert names == {"lean_check", "lean_step", "lean_resolve", "lean_premises"}


def test_mcp_stdio_loop() -> None:
    srv = McpServer(lambda _m, _p: kernel_reply("Success"))
    stdin = io.StringIO('{"jsonrpc":"2.0","id":1,"method":"ping"}\nnot json\n')
    stdout = io.StringIO()
    serve(srv, stdin, stdout)
    lines = [json.loads(x) for x in stdout.getvalue().splitlines()]
    assert lines[0] == {"jsonrpc": "2.0", "id": 1, "result": {}}
    assert lines[1]["error"]["code"] == -32700


@pytest.mark.requirement("GM-PRP-005")
def test_diagnostics_are_typed_hints() -> None:
    entries: list[dict[str, Any]] = [
        {"prefix": ["rw [div_le_iff hb]"], "result": {"step": "Failed", "errors": ["Unknown identifier `div_le_iff`"]}},
        {"prefix": ["linarith"], "result": {"step": "Failed", "errors": ["linarith failed to find a contradiction"]}},
        {"prefix": ["nlinarith"], "result": {"step": "Timeout", "budget": "maxHeartbeats 200000"}},
        {"prefix": ["simp"], "kernel_refused": {"tag": "Rejection", "code": "F-KRN-KERNEL-REJECTED"}},
    ]
    kinds = [d.kind for d in diagnostics_of(entries)]
    assert kinds == ["unknown-name", "tactic-failed", "budget", "kernel-refused"]


@pytest.mark.requirement("GM-PRP-005")
def test_only_an_accepted_reply_certifies() -> None:
    req = {"judgment": "span_obstruction", "generators": [[1, 0]], "target": [0, 1]}
    refused = {"outcome": {"tag": "Rejection", "code": "F-PRP-OBSTRUCTION-REFUSED"}}
    refused_with_class = {"outcome": {"tag": "Rejection", "value": {"class": "span-obstruction"}}}
    assert certify(req, refused_with_class) is None
    wrong_route = {"outcome": {"tag": "Success", "value": {"class": "local-invariant-obstruction"}}}
    assert certify(req, refused) is None
    assert certify(req, wrong_route) is None


@pytest.mark.requirement("GM-PRP-004")
def test_a_local_task_refuses_another_goal() -> None:
    task = LocalTask("Z", "n ≡ 0 (mod 3)", "∀ n : ℤ, n % 3 = 0 → n ^ 3 % 9 = 0")
    task.require_goal("∀ n : ℤ, n % 3 = 0 → n ^ 3 % 9 = 0")
    with pytest.raises(GoalDriftError):
        task.require_goal("∀ n : ℤ, n % 3 = 0 → n ^ 3 % 9 ≤ 8")


@pytest.mark.requirement("GM-PRP-005")
def test_the_ledger_refuses_what_is_not_certified(tmp_path: Path) -> None:
    req = {"judgment": "span_obstruction", "generators": [[1, 0]], "target": [0, 1]}
    accepted = {
        "outcome": {"tag": "Success", "value": {"class": "span-obstruction", "dual_certificate": [0, 1]}},
        "kernel_consistency_hash": "h",
    }
    ob = certify(req, accepted)
    assert ob is not None
    ledger = ObstructionLedger(EventLog(tmp_path / "ob.jsonl"))
    assert not ledger.admit(ob).duplicate
    assert ledger.admit(ob).duplicate
    diag = diagnostics_of([{"prefix": ["simp"], "result": {"step": "Failed", "errors": ["simp made no progress"]}}])[0]
    for bad in (diag, accepted, req):
        with pytest.raises(ObstructionRefusal):
            ledger.admit(bad)
    assert len(ledger.log) == 1


def eval_row(i: str, outcome: str, bucket: str = "m5") -> dict[str, Any]:
    return {
        "id": i,
        "outcome": outcome,
        "bucket": bucket,
        "kernel_calls": 10,
        "expansions": 2,
        "completion_tokens": 50,
        "seconds": 1.5,
    }


@pytest.mark.requirement("GM-RSJ-014", "GM-PRP-008")
def test_evaluation_counts_every_constructor_with_its_denominator() -> None:
    b = EvalBudget(24, 300, 90.0, 8)
    run = make_run(
        "local-model",
        "bfs",
        "s" * 64,
        b,
        [eval_row("a", "Success"), eval_row("b", "Timeout"), eval_row("c", "Rejection"), eval_row("d", "Weird")],
    )
    c = run.counts()
    assert (c["Success"], c["Timeout"], c["Rejection"], c["Unknown"], c["Weird"]) == (1, 1, 1, 0, 1)
    table = render([run])
    assert "| local-model | bfs |" in table
    assert "| 1 | 1 | 0 | 1 | 1 | 4 |" in table
    assert "| pure-symbolic | not run |" in table
    assert "| hosted-model | not run |" in table


@pytest.mark.requirement("GM-PRP-008")
def test_a_run_refuses_rows_of_another_tier() -> None:
    b = EvalBudget(24, 300, 90.0, 8)
    with pytest.raises(TierMixedError):
        make_run("local-model", "bfs", "s", b, [{**eval_row("a", "Success"), "tier": "hosted-model"}])


@pytest.mark.requirement("GM-RSJ-012")
def test_one_budget_is_reported_not_compared() -> None:
    b1, b2 = EvalBudget(24, 300, 90.0, 8), EvalBudget(12, 150, 45.0, 8)
    one = render([make_run("pure-symbolic", "portfolio", "p", b1, [eval_row("a", "Success")])])
    assert "not compared" in one
    two = render(
        [
            make_run("pure-symbolic", "portfolio", "p", b1, [eval_row("a", "Success")]),
            make_run("pure-symbolic", "portfolio", "p", b2, [eval_row("a", "Timeout")]),
        ]
    )
    assert "not compared" not in two
