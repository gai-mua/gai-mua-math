"""The invention loop's judgments through the kernel (M4-6): T-TGD-007 to T-TGD-010, Problem 11, `[GM-EVO-197]`.

`prm_*` (`GaiMua.Discover.Promote`), `evo_*` (`GaiMua.Inert`, `GaiMua.Promotion.campaign`), and the gated registry
of `gaimua.discover.promote` over them.
"""

from __future__ import annotations

from collections.abc import Iterator
from pathlib import Path
from typing import Any

import pytest

from gaimua.discover import promote
from gaimua.kernel_client import KernelConfig, KernelProcess
from gaimua.proposers.premise import PremiseProposer
from gaimua.proposers.protocol import ProposalRequest, Tactic
from gaimua.store.eventlog import EventLog

pytestmark = pytest.mark.lean

EV: dict[str, Any] = {"template": "t", "worlds": 2, "preservation_theorem": "p", "admission": True}
CAMPAIGN = "F-PRO-CAMPAIGN-EXTENDS-CATALOGUE"


@pytest.fixture(scope="module")
def k() -> Iterator[KernelProcess]:
    cfg = KernelConfig()
    if not cfg.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(cfg) as kp:
        yield kp


def caller(k: KernelProcess) -> promote.Call:
    def call(m: str, p: dict[str, Any]) -> dict[str, Any]:
        return k.call(m, p).result

    return call


def judge(k: KernelProcess, **p: Any) -> dict[str, Any]:
    return k.call("judge", p).result["outcome"]


def code(k: KernelProcess, **p: Any) -> str:
    out = judge(k, **p)
    assert out["tag"] != "Success", out
    return str(out["code"])


def entry(id_: str, role: str = "r", cost: int = 10, parents: list[str] | None = None) -> promote.Entry:
    return promote.Entry(
        id=id_,
        kind="operator",
        role=role,
        obligation="Success",
        admitted=True,
        worlds=["W1", "W2"],
        claimed=["N2", "N3"],
        evidence=EV,
        cost=cost,
        parents=parents or [],
    )


def key(id_: str, *, survived: bool, implications: list[dict[str, str]], length: int) -> promote.ValueKey:
    return promote.ValueKey(id_, survived, implications, relevance=0, unity=0, depth=0, novelty=0, length=length)


def rec() -> list[dict[str, Any]]:
    return promote.reward(proved=True, novelty_top=2, support=2, cost=10, safe=True)


@pytest.mark.requirement("GM-TGD-007")
def test_t_tgd_007_novelty_lowered(k: KernelProcess) -> None:
    out = judge(k, judgment="prm_claim", evidence=EV, claimed=["N2", "N3"], published=["N2"], external="")
    assert out["tag"] == "Success"
    assert out["value"]["kept"] == ["N2"]
    assert out["value"]["top"] == "N2"
    assert code(k, judgment="prm_claim", evidence=EV, claimed=["N3"], published=["N3"]) == "F-TGD-NOVELTY-UNSUPPORTED"
    new = code(k, judgment="prm_claim", evidence=EV, claimed=["N2"], published=["N2"], external="new")
    assert new == "F-NOV-PROHIBITED-PUBLICATION"
    gap = {"language_gap": "0" * 64, "acceptance": True}
    assert judge(k, judgment="prm_claim", evidence=gap, claimed=["N3"], published=["N3"])["value"]["kept"] == ["N3"]


@pytest.mark.requirement("GM-TGD-008")
def test_t_tgd_008_gate_registry_rollback(k: KernelProcess, tmp_path: Path) -> None:
    reg = promote.Registry(EventLog(tmp_path / "registry.jsonl"), caller(k))
    a = reg.promote(entry("opA", cost=10))
    assert a.admitted, a
    assert a.novelty == ["N2"]
    b = reg.promote(entry("opB", cost=50))  # same role, dearer, nothing better: robustly dominated by opA
    assert not b.admitted
    assert b.refusal is not None
    assert b.refusal["code"] == "F-TGD-PROMOTION-DOMINATED"
    assert reg.promote(entry("opC", role="s", parents=["opA"])).admitted
    assert reg.head() == "opC"
    assert [r["event"]["promote"] for r in reg.active()] == ["opA", "opC"]
    dag = reg.dag()
    assert dag["acyclic"]
    assert dag["edges"] == [{"from": "opA", "to": "opC"}]
    assert not reg.promote(entry("opD", role="t", parents=["opZ"])).admitted  # parent not an earlier entry
    assert not reg.rollback("opA", "not the head").admitted
    assert reg.rollback("opC", "test").admitted
    assert reg.head() == "opA"
    assert [r["event"]["promote"] for r in reg.active()] == ["opA"]
    assert len(reg.records()) == 3  # the history stays: two promotions and the rollback
    assert reg.rollback("opA", "test").admitted
    assert reg.head() == "genesis"
    assert reg.active() == []


@pytest.mark.requirement("GM-TGD-008")
def test_t_tgd_008_gate_refusals(k: KernelProcess) -> None:
    base = {
        "kind": "operator",
        "target": "discover.operators",
        "obligation": "Success",
        "admitted": True,
        "worlds": 2,
        "claimed": ["N2"],
        "published": ["N2"],
        "reward": rec(),
        "head": "genesis",
        "predecessor": "genesis",
    }
    common = {"judgment": "prm_gate", "required": list(promote.REQUIRED), "evidence": EV}

    def gate(**over: Any) -> str:
        return code(k, **common, trusted=list(promote.TRUSTED), competitors=[], request={**base, **over})

    assert gate(target="GaiMua.Core") == "F-EVC-AUTHORITY-CONFUSED"
    assert gate(target="signing") == "F-EVC-AUTHORITY-CONFUSED"
    assert gate(kind="kernel-patch") == "F-TGD-PROMOTION-UNGATED"
    assert gate(obligation="Unknown") == "F-GAT-EVIDENCE-ABSENT"
    assert gate(worlds=1) == "F-GAT-EVIDENCE-ABSENT"
    assert gate(published=["N4"]) == "F-TGD-NOVELTY-UNSUPPORTED"
    assert gate(reward=rec()[:7]) == "F-RWD-COORDINATE-FAILURE"
    assert gate(predecessor="opX") == "F-PRO-FRONTIER-CONFLICT"
    ok = judge(k, **common, trusted=list(promote.TRUSTED), competitors=[], request=base)
    assert ok["tag"] == "Success"
    assert ok["value"]["novelty"] == ["N2"]
    unresolved = rec()
    unresolved[5] = {"coord": "r_cost", "value": {"unknown": "not metered"}}
    out = judge(k, **common, trusted=[], competitors=[unresolved], request=base)
    assert out["tag"] == "Success"  # an unresolved comparison is not a domination
    log = [{"promote": "opA", "parents": [], "predecessor": "genesis"}]
    stale = code(k, judgment="prm_promote", log=log, entry_id="opB", parents=[], predecessor="genesis")
    assert stale == "F-PRO-FRONTIER-CONFLICT"
    cyc = [
        {"promote": "a", "parents": ["b"], "predecessor": "genesis"},
        {"promote": "b", "parents": [], "predecessor": "a"},
    ]
    assert code(k, judgment="prm_lineage", log=cyc) == "F-TGD-LINEAGE-CYCLE"


@pytest.mark.requirement("GM-TGD-009")
def test_t_tgd_009_order(k: KernelProcess) -> None:
    call = caller(k)
    checked = [{"implication": "C ⇒ X", "outcome": "Success"}]
    dead = promote.ValueKey("dead", False, checked * 3, relevance=9, unity=9, depth=9, novelty=7, length=1)  # noqa: FBT003
    keys = [
        dead,
        key("live-short", survived=True, implications=[], length=10),
        key("live-strong", survived=True, implications=checked, length=99),
    ]
    assert promote.order(call, keys) == ["live-strong", "live-short", "dead"]
    unchecked = [{"implication": "C ⇒ Y", "outcome": "Unknown"}]
    assert promote.efficacy(call, checked + unchecked) == 1
    assert promote.order(call, [key("u", survived=True, implications=unchecked, length=1)]) == ["u"]
    assert code(k, judgment="prm_order", reading="status", counted=[], keys=[]) == "F-CJG-FREQUENCY-AS-STATUS"
    refused = code(k, judgment="prm_order", reading="investigation", counted=unchecked, keys=[])
    assert refused == "F-TGD-IMPLICATION-UNCHECKED"
    assert promote.relevance(call, [("C", "X"), ("X", "T"), ("C", "T")], {"T": 5, "X": 2}, "C") == 7


@pytest.mark.requirement("GM-TGD-010")
def test_t_tgd_010_package(k: KernelProcess) -> None:
    d = "a" * 64
    base = {"definition": True, "notation": True, "documentation": True, "fidelity_seal": d, "receipt_seal": d}
    assert judge(k, judgment="prm_package", **base)["tag"] == "Success"
    assert code(k, judgment="prm_package", **{**base, "notation": False}) == "F-TGD-PACKAGE-INCOMPLETE"
    assert code(k, judgment="prm_package", **{**base, "receipt_seal": "b" * 64}) == "F-TGD-FIDELITY-UNBOUND"
    assert code(k, judgment="prm_package", **{**base, "meaning_from_name": True}) == "F-GML-NAME-AS-IDENTITY"


@pytest.mark.requirement("GM-EVO-002")
def test_problem_11_routes(k: KernelProcess) -> None:
    looped = {"iter": {"n": 3, "body": {"call": "prepare_promotion_request"}}}
    out = judge(k, judgment="evo_compose", composition={"feed": [{"call": "assemble_evidence"}, looped]})
    assert out["tag"] == "Success"
    assert out["value"]["decided_by"] == "GaiMua.Inert.problem_11 (ring R1)"
    bad = {"seq": [{"call": "submit_candidate"}, {"call": "promote_now"}]}
    assert code(k, judgment="evo_compose", composition=bad) == "F-EVC-CAPABILITY-DENIED"
    assert code(k, judgment="evo_target", target="proof-kernel-and-axioms", trusted=[]) == "F-EVC-AUTHORITY-CONFUSED"
    ok = judge(k, judgment="evo_target", target="discover.operators", trusted=list(promote.TRUSTED))
    assert ok["tag"] == "Success"
    stronger = [{"name": "describe_module", "effect": "promote"}]
    assert code(k, judgment="evo_surface", methods=stronger) == "F-EVC-CAPABILITY-DENIED"


@pytest.mark.requirement("GM-EVO-197")
def test_t_pro_025_campaign(k: KernelProcess) -> None:
    term = ["candidates", "receipts", "failures", "abstentions", "unsigned-requests"]
    ok = {"catalogue": ["V6-001", "V6-002"], "used": ["V6-001"], "depth": 2, "bound": 3, "immutable": True}
    ok["terminal"] = term
    assert judge(k, judgment="evo_campaign", **ok)["tag"] == "Success"
    assert code(k, judgment="evo_campaign", **{**ok, "used": ["V6-999"]}) == CAMPAIGN
    assert code(k, judgment="evo_campaign", **{**ok, "depth": 4}) == CAMPAIGN
    assert code(k, judgment="evo_campaign", **{**ok, "self_certified": True}) == CAMPAIGN


@pytest.mark.requirement("GM-TGD-008")
def test_promoted_lemmas_and_families(k: KernelProcess, tmp_path: Path) -> None:
    call = caller(k)
    reg = promote.Registry(EventLog(tmp_path / "registry.jsonl"), call)
    lemma = promote.Entry(
        id="lemma:x",
        kind="lemma",
        role="lemma/x",
        obligation="Success",
        admitted=True,
        worlds=["W"],
        claimed=[],
        evidence={},
        cost=1,
        payload={"statement": "∀ n : ℕ, n + 0 = n", "proof": "by\n  intro n\n  rfl"},
    )
    assert reg.promote(lemma).admitted
    prop = PremiseProposer(call, lemmas=promote.lemmas_of(reg))
    rec = prop.propose(ProposalRequest("t", "∀ m : ℕ, m + 0 = m", ("⊢ ∀ m : ℕ, m + 0 = m",)))
    first = next(c.tactic for c in rec.candidates if isinstance(c, Tactic))
    assert first == "have hlemma0 : (∀ n : ℕ, n + 0 = n) := (by\n        intro n\n        rfl)"
    bad = promote.promote_family(reg, "fake", ("1 = 2", "rfl"), ["line-a", "line-b"], 1)
    assert not bad.admitted
    assert bad.refusal is not None
    assert bad.refusal["code"] == "F-GAT-EVIDENCE-ABSENT"
    assert promote.families(reg) == []
