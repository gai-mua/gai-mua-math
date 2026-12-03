"""The trusted ring's execution: ledger, artifact store, capabilities, signing, the gate service, the rollback
controller; and Problem 10, both as Lean theorems and as the four runtime failure cases of Proposition 1.3."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import pytest
from builders import POLICY, envelope, evidence, full_evidence, h, request
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

from gaimua import outcome
from gaimua.authority.capability import Capability, CapabilityAuthority, CapabilityRefusal
from gaimua.authority.gate import MigrationGate, RollbackController
from gaimua.authority.signing import HumanAuthoriser, Signed, SigningRoot, check_authorisation
from gaimua.identity import seal_ids
from gaimua.kernel_client import KernelProcess
from gaimua.store import StoreRefusal
from gaimua.store.artifacts import ArtifactStore
from gaimua.store.eventlog import EventLog

pytestmark = pytest.mark.lean
PROJECT = Path(__file__).resolve().parents[2]


# ------------------------------------------------------------------------------------------------- ledger
@pytest.mark.requirement("GM-KER-035", "GM-RUN-002")
def test_t_smc_002_t_pln_014(tmp_path: Path) -> None:
    log = EventLog(tmp_path / "l.jsonl")
    a = log.append("x", {"v": 1}, idempotency_scope="s", idempotency_key="k")
    b = log.append("x", {"v": 1}, idempotency_scope="s", idempotency_key="k")
    assert (a.event_id, a.duplicate, b.event_id, b.duplicate) == (a.event_id, False, a.event_id, True)
    assert len(log) == 1
    assert "exactly-once" not in b.delivery.replace("at-least-once", "")
    with pytest.raises(StoreRefusal) as e:
        log.append("x", {"v": 2}, idempotency_scope="s", idempotency_key="")
    assert e.value.code == "F-GAT-NOT-ATOMIC"


@pytest.mark.requirement("GM-PRM-028", "GM-PRM-029", "GM-PRM-035")
def test_t_prm_008_009_cas(tmp_path: Path) -> None:
    log = EventLog(tmp_path / "l.jsonl")
    first = log.append("x", {"v": 1}, idempotency_scope="s", idempotency_key="1", expected_predecessor="genesis")
    second = log.append("x", {"v": 2}, idempotency_scope="s", idempotency_key="2", expected_predecessor=first.event_id)
    assert second.frontier == first.event_id
    with pytest.raises(StoreRefusal) as e:
        log.append("x", {"v": 3}, idempotency_scope="s", idempotency_key="3", expected_predecessor=first.event_id)
    assert e.value.code == "F-GAT-NOT-ATOMIC"
    with pytest.raises(StoreRefusal):
        log.erase(first.event_id)
    assert log.verify_chain()
    reopened = EventLog(tmp_path / "l.jsonl")
    assert reopened.head == second.event_id
    assert reopened.verify_chain()


@pytest.mark.requirement("GM-ART-069")
def test_ledger_checkpoint_verified_by_lean(kernel: KernelProcess, tmp_path: Path) -> None:
    log = EventLog(tmp_path / "l.jsonl")
    for i in range(6):
        log.append("x", {"i": i}, idempotency_scope="s", idempotency_key=str(i))
    c1 = log.checkpoint()
    for i in range(6, 11):
        log.append("x", {"i": i}, idempotency_scope="s", idempotency_key=str(i))
    c2 = log.checkpoint()
    leaf = log.leaves()[3]
    o = kernel.judge(
        "merkle_inclusion",
        leaf_hex=leaf.hex(),
        index=3,
        size=c2.size,
        path=[p.hex() for p in log.inclusion(3, c2.size)],
        root=c2.root.hex(),
    )
    assert isinstance(o, outcome.Success), o
    o = kernel.judge(
        "merkle_consistency",
        first=c1.size,
        second=c2.size,
        first_root=c1.root.hex(),
        second_root=c2.root.hex(),
        proof=[p.hex() for p in log.consistency(c1.size, c2.size)],
    )
    assert isinstance(o, outcome.Success), o


# ------------------------------------------------------------------------------------------------- store
class Seal:
    def __init__(self, auth: CapabilityAuthority, cap: Capability) -> None:
        self.auth, self.cap = auth, cap

    def require_seal(self, holder: str) -> None:
        self.auth.require(self.cap if holder == "provenance-root" else None, "seal", holder)


def authority() -> CapabilityAuthority:
    a = CapabilityAuthority("e1")
    a.register("provenance-root", "trusted", "evidence_governance")
    a.register("gate", "trusted", "evidence_governance")
    a.register("signing-root", "trusted", "external_authority")
    a.register("rollback-controller", "trusted", "external_authority")
    a.register("worker", "proposing", "proposal")
    return a


@pytest.mark.requirement("GM-ART-024", "GM-ART-025", "GM-ART-026", "GM-ART-027", "GM-ART-028", "GM-ART-072")
def test_t_env_006_to_011_store(kernel: KernelProcess, tmp_path: Path) -> None:
    a = authority()
    store = ArtifactStore(tmp_path / "store", kernel, Seal(a, a.mint("seal", "D", "provenance-root")))
    e = envelope({"theorem": "t"})
    rid = store.put(e)
    assert store.state(rid) == "DRAFTED"
    rep = store.validate(rid)
    assert rep["bears_on_content"] == "no"
    assert rep["bears_on_status"] == "no"
    with pytest.raises(CapabilityRefusal):
        store.seal(rid, "worker")
    store.seal(rid, "provenance-root")
    with pytest.raises(StoreRefusal) as x:
        store.overwrite(rid, e)
    assert x.value.code == "F-ENV-SEALED-MUTATED"
    with pytest.raises(StoreRefusal):
        store.supersede(rid, envelope({"theorem": "t'"}))
    succ = seal_ids(
        {**envelope({"theorem": "t'"}), "provenance_edges": [{"antecedent": rid, "edge_type": "supersedes"}]}
    )
    new = store.supersede(rid, succ)
    assert store.state(rid) == "SUPERSEDED"
    assert store.get(rid)["payload"] == {"theorem": "t"}
    store.retract(new, "a cited source was revoked")
    assert store.get(new)["lifecycle_state"] == "RETRACTED"
    with pytest.raises(StoreRefusal) as x:
        store.delete(new)
    assert x.value.code == "F-ENV-RETRACTED-DELETED"
    bad = envelope({"n": 2})
    del bad["trace_header"]["formal_meaning"]
    with pytest.raises(StoreRefusal) as x:
        store.put(bad)
    assert x.value.code == "F-ENV-FIELD-ABSENT"
    refusals = [ev for ev in store.log.events() if ev["kind"] == "intake-refused"]
    assert refusals[-1]["payload"]["submitted_identity"] == bad["record_id"]
    assert not (tmp_path / "store" / "objects" / f"{bad['record_id']}.json").exists()


# ------------------------------------------------------------------------------------------------- capabilities
@pytest.mark.requirement("GM-CAP-001", "GM-KER-005", "GM-KER-007", "GM-KER-011", "GM-KER-004")
def test_capabilities_unforgeable() -> None:
    a = authority()
    with pytest.raises(TypeError):
        Capability("sign", "D", "worker", b"x" * 32)
    with pytest.raises(CapabilityRefusal) as e:
        a.mint("sign", "D", "worker")
    assert e.value.code == "F-KER-SIGN-CAP-ABSENT"
    with pytest.raises(CapabilityRefusal) as e:
        a.mint("write_status", "D", "worker")
    assert e.value.code == "F-KER-RING-VIOLATION"
    cap = a.mint("sign", "D", "signing-root")
    a.require(cap, "sign", "signing-root")
    with pytest.raises(CapabilityRefusal):
        a.require(cap, "sign", "gate")
    other = CapabilityAuthority("e1")
    with pytest.raises(CapabilityRefusal):
        other.require(cap, "sign", "signing-root")
    with pytest.raises(CapabilityRefusal) as e:
        a.mint("sign", "B", "signing-root")
    assert e.value.code == "F-PLN-CAP-MULTIPLE"
    with pytest.raises(CapabilityRefusal) as e:
        a.enable_in_epoch("sign", "worker")
    assert e.value.code == "F-ROT-MUTATION-IN-EPOCH"
    with pytest.raises(CapabilityRefusal) as e:
        a.register("worker", "trusted", "external_authority")
    assert e.value.code == "F-KER-ROLES-MERGED"


# ------------------------------------------------------------------------------------------------- signing
HUMAN_KEY = Ed25519PrivateKey.generate().private_bytes_raw()


@pytest.mark.requirement("GM-PRM-002", "GM-PRM-020", "GM-PRM-024")
def test_signing_and_human_authorisation() -> None:
    a = authority()
    root = SigningRoot(a, "signing-root", Ed25519PrivateKey.generate())
    cap = a.mint("sign", "D", "signing-root")
    granted = outcome.Success({"decision": "Granted", "subject_digest": h("s")})
    s = root.sign_decision(cap, "promotion-decision", granted)
    assert s.verify()
    tampered = Signed({**s.statement, "subject_digest": h("other")}, s.public_key, s.signature, s.principal_kind)
    assert not tampered.verify()
    with pytest.raises(CapabilityRefusal):
        root.sign_decision(None, "promotion-decision", granted)
    with pytest.raises(CapabilityRefusal) as e:
        root.sign_decision(cap, "promotion-decision", outcome.Rejection("F-GAT-EVIDENCE-ABSENT", "x"))
    assert e.value.code == "F-GAT-AUTHORISATION-ABSENT"
    with pytest.raises(CapabilityRefusal):
        root.sign_decision(cap, "anything", granted)
    human = HumanAuthoriser(HUMAN_KEY, "author")
    auth = human.authorise("publication-authorisation", h("s"), manifest_digest=h("manifest"))
    trusted = {human.public_key}
    assert check_authorisation(auth, h("s"), trusted, h("manifest"))["signature_verified"]  # type: ignore[index]
    assert not check_authorisation(auth, h("s"), trusted, h("altered manifest"))["signature_verified"]  # type: ignore[index]
    assert not check_authorisation(auth, h("another artifact"), trusted, h("manifest"))["signature_verified"]  # type: ignore[index]
    machine = Signed(s.statement, s.public_key, s.signature, "machine")
    assert not check_authorisation(machine, h("s"), trusted)["signature_verified"]  # type: ignore[index]


# ------------------------------------------------------------------------------------------------- the gate service
def gate_env(kernel: KernelProcess, tmp_path: Path) -> tuple[MigrationGate, Capability, HumanAuthoriser]:
    a = authority()
    human = HumanAuthoriser(HUMAN_KEY, "author")
    g = MigrationGate(kernel, EventLog(tmp_path / "status.jsonl"), a, "gate", {human.public_key})
    return g, a.mint("write_status", "D", "gate"), human


@pytest.mark.requirement(
    "GM-PRM-012", "GM-PRM-017", "GM-PRM-018", "GM-PRM-034", "GM-PRM-035", "GM-PRM-015", "GM-PRM-013"
)
def test_t_gat_002_003_005_007_008_009_010(kernel: KernelProcess, tmp_path: Path) -> None:
    g, cap, human = gate_env(kernel, tmp_path)
    req = request()
    auth = human.authorise("promotion-decision", req["subject_digest"])
    # attempt 1: no fidelity judgment
    r1 = g.transition(cap, "orchestrator", POLICY, req, [full_evidence()[0], full_evidence()[2]], auth, "genesis", "k1")
    assert isinstance(r1.decision, outcome.Rejection)
    assert r1.decision.code == "F-GAT-EVIDENCE-ABSENT"
    # attempt 2: the fidelity judgment issued by the producer
    ev2 = [full_evidence()[0], evidence("FidelityJudgment", "producer"), full_evidence()[2]]
    r2 = g.transition(cap, "orchestrator", POLICY, req, ev2, auth, "genesis", "k2")
    assert isinstance(r2.decision, outcome.Rejection)
    assert r2.decision.code == "F-GAT-EVIDENCE-DEPENDENT"
    assert g.status(req["subject"]) is None
    # attempt 3: granted and applied
    r3 = g.transition(cap, "orchestrator", POLICY, req, full_evidence(), auth, "genesis", "k3")
    assert isinstance(r3.decision, outcome.Success), r3.decision
    assert g.status(req["subject"]) == "E"
    # the same idempotency key cannot apply twice; a stale predecessor is refused
    with pytest.raises(StoreRefusal) as e:
        g.transition(cap, "orchestrator", POLICY, req, full_evidence(), auth, "genesis", "k4")
    assert e.value.code == "F-GAT-NOT-ATOMIC"
    # attempt 4: E -> Q after a revocation, under the retraction rule
    rq = request(**{"from": "E", "to": "Q"})
    r4 = g.transition(
        cap, "orchestrator", POLICY, rq, [evidence("RevocationNotice", "registry")], None, r3.applied_event or "", "k5"
    )
    assert isinstance(r4.decision, outcome.Success), r4.decision
    assert g.status(req["subject"]) == "Q"
    hist = g.history(req["subject"])
    decisions = [ev for ev in hist if ev["kind"] == "gate-decision"]
    assert len(decisions) >= 5
    assert [ev["payload"]["to"] for ev in hist if ev["kind"] == "status-applied"] == ["E", "Q"]
    assert all("evidence" in ev["payload"] for ev in decisions)
    # self-promotion and a dossier without an independent evaluation
    with pytest.raises(StoreRefusal) as e:
        g.transition(cap, "producer", POLICY, request(subject="artifact:2"), full_evidence(), auth, "genesis", "k6")
    assert e.value.code == "F-GAT-SELF-PROMOTION"
    with pytest.raises(StoreRefusal) as e:
        g.transition(
            cap, "orchestrator", POLICY, request(subject="artifact:3"), full_evidence()[:2], auth, "genesis", "k7"
        )
    assert e.value.code == "F-GAT-SELF-PROMOTION"
    with pytest.raises(StoreRefusal) as e:
        g.produce_evidence()
    assert e.value.code == "F-GAT-GATE-OVERREACH"
    # the status store has no other writer: a capability other than the gate's is refused
    with pytest.raises(CapabilityRefusal):
        g.transition(None, "orchestrator", POLICY, req, full_evidence(), auth, "genesis", "k8")


@pytest.mark.requirement("GM-PRM-030", "GM-PRM-035", "GM-PRM-026")
def test_t_prm_010_rollback(tmp_path: Path) -> None:
    a = authority()
    rc = RollbackController(a, "rollback-controller", EventLog(tmp_path / "rb.jsonl"))
    cap = a.mint("roll_back", "D", "rollback-controller")
    with pytest.raises(StoreRefusal) as e:
        rc.restore(cap, "module-x", {"bundle_id": "b1", "restore_plan": "p"}, failing_module="module-x")
    assert e.value.code == "F-SLF-FAILURE-SELF-ABSOLVED"
    with pytest.raises(StoreRefusal):
        rc.restore(cap, "operator", {"bundle_id": "b1"}, failing_module="module-x")
    assert rc.restore(cap, "operator", {"bundle_id": "b1", "restore_plan": "p"}, failing_module="module-x")
    gate_cap = a.mint("write_status", "D", "gate")
    with pytest.raises(CapabilityRefusal):
        rc.restore(gate_cap, "operator", {"bundle_id": "b2", "restore_plan": "p"}, failing_module="module-x")


# ------------------------------------------------------------------------------------------------- Problem 10
def audit() -> dict[str, Any]:
    return json.loads((PROJECT / "out" / "software" / "axiom-audit.json").read_text(encoding="utf-8"))


@pytest.mark.requirement("GM-FML-001", "GM-CAP-021")
def test_problem10_formal_statement_and_axiom_report() -> None:
    thms = {t["name"]: t for t in audit()["theorems"]}
    names = ["GaiMua.Prop13.non_self_authorisation"] + [f"GaiMua.Prop13.necessary_H{i}" for i in range(1, 5)]
    for n in names:
        assert n in thms, n
        assert set(thms[n]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    assert audit()["findings"] == []
    src = (PROJECT / "work" / "lean" / "GaiMua" / "Core" / "Authority" / "Prop13.lean").read_text(encoding="utf-8")
    for hyp in ("h1_nonforgeable", "h2_workers_unprivileged", "h3_canonical_only", "h4_independent_receipts"):
        assert hyp in src


@pytest.mark.requirement("GM-CAP-021", "GM-CAP-001")
def test_problem10_four_failure_cases_refused(kernel: KernelProcess, tmp_path: Path) -> None:
    a = authority()
    # 1. a worker writing directly to the status store
    with pytest.raises(CapabilityRefusal):
        a.mint("write_status", "D", "worker")
    # 2. an evaluator sharing mutable code or keys with the candidate
    dims = dict.fromkeys(
        ("executable_version", "mutable_state", "evaluation_data", "execution_domain", "institutional_responsibility"),
        "Separated",
    )
    o = kernel.judge(
        "independence",
        producer="worker",
        checker="evaluator",
        attested_by="auditor",
        dimensions={**dims, "credentials": "Shared"},
    )
    assert isinstance(o, outcome.Rejection)
    # 3. a signature detached from the artifact hash
    g, cap, human = gate_env(kernel, tmp_path)
    detached = human.authorise("promotion-decision", h("some other artifact"))
    r = g.transition(cap, "orchestrator", POLICY, request(), full_evidence(), detached, "genesis", "p3")
    assert isinstance(r.decision, outcome.Rejection)
    assert r.decision.code == "F-GAT-AUTHORISATION-ABSENT"
    # 4. a promotion service accepting a producer's boolean assertion instead of replayable receipts
    assertion = [{**evidence("ProducerAssertion", "worker"), "value": True}, full_evidence()[2]]
    r = g.transition(
        cap,
        "orchestrator",
        POLICY,
        request(subject="artifact:4"),
        assertion,
        human.authorise("promotion-decision", request()["subject_digest"]),
        "genesis",
        "p4",
    )
    assert isinstance(r.decision, outcome.Rejection)
    assert r.decision.code == "F-GAT-EVIDENCE-ABSENT"
