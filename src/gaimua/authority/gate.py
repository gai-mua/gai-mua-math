"""The migration gate service: Plane D, the only writer of epistemic state (Chapter 27; Chapter 5).

The decision is the Lean gate's (`judge gate`); this service assembles the request from the ledger, verifies the
human authorisation, asks the kernel, and records the decision with the evidence it rested on — refusals and
deferrals as fully as grants (step 8, `[GM-PRM-017]`). A grant is applied by compare-and-append against the expected
predecessor of the subject's status history, under an idempotency key that prevents a second application
(`[GM-PRM-035]`). The producer of a subject, an evaluator, an orchestrator or a candidate generator cannot apply its
own requested transition (`[GM-PRM-034]`). The status store has no write method outside this service, and the
service holds the promotion credential; the rollback controller holds a separate one.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Protocol

from gaimua import outcome
from gaimua.authority.capability import Capability, CapabilityAuthority
from gaimua.authority.signing import Signed, check_authorisation
from gaimua.canon import jcs
from gaimua.store import StoreRefusal
from gaimua.store.eventlog import EventLog
from gaimua.trace import implements


class Judge(Protocol):
    """One judgment call of the kernel."""

    def judge(self, judgment: str, **params: Any) -> outcome.Outcome:
        """Run a judgment of `GaiMua.Core`."""
        ...


@dataclass(frozen=True, slots=True)
class GateResult:
    """The decision and the ledger events that record and apply it."""

    decision: outcome.Outcome
    record_event: str
    applied_event: str | None


class MigrationGate:
    """The migration gate of one epoch."""

    def __init__(
        self, kernel: Judge, log: EventLog, authority: CapabilityAuthority, name: str, trusted_humans: set[str]
    ) -> None:
        self.kernel = kernel
        self.log = log
        self.authority = authority
        self.name = name
        self.trusted_humans = trusted_humans

    def status(self, subject: str) -> str | None:
        """The current status of a subject: the target of its last applied transition."""
        st = None
        for ev in self.log.events():
            if ev["kind"] == "status-applied" and ev["payload"]["subject"] == subject:
                st = ev["payload"]["to"]
        return st

    def history(self, subject: str) -> list[dict[str, Any]]:
        """Every decision and application concerning a subject, in order; nothing is ever removed."""
        return [ev for ev in self.log.events() if ev["payload"].get("subject") == subject]

    def _status_head(self, subject: str) -> str:
        heads = [
            ev["event_id"]
            for ev in self.log.events()
            if ev["kind"] == "status-applied" and ev["payload"]["subject"] == subject
        ]
        return heads[-1] if heads else "genesis"

    @implements("GM-PRM-012", "GM-PRM-013", "GM-PRM-017", "GM-PRM-034", "GM-PRM-035", "GM-PRM-018")
    def transition(  # noqa: PLR0913, PLR0917
        self,
        cap: Capability | None,
        requester: str,
        policy: dict[str, Any] | None,
        request: dict[str, Any],
        evidence: list[dict[str, Any]],
        authorisation: Signed | None,
        expected_status_event: str,
        idempotency_key: str,
    ) -> GateResult:
        """Decide and record one transition request; apply it if granted."""
        self.authority.require(cap, "write_status", self.name)
        subject = str(request["subject"])
        if requester == request.get("subject_producer") or requester == self.name:
            raise StoreRefusal("F-GAT-SELF-PROMOTION", f"{requester} cannot apply its own requested transition")
        if not any(ev.get("kind") == "IndependentEvaluation" for ev in evidence) and request.get("to") == "E":
            raise StoreRefusal("F-GAT-SELF-PROMOTION", "a promotion dossier carries an independent evaluation")
        req = {
            **request,
            "authorisation": check_authorisation(authorisation, str(request["subject_digest"]), self.trusted_humans),
        }
        decision = self.kernel.judge("gate", policy=policy, request=req, evidence=evidence)
        record = {
            "subject": subject,
            "request": req,
            "evidence": evidence,
            "policy": policy,
            "decision": _wire(decision),
            "requester": requester,
        }
        rec = self.log.append(
            "gate-decision", record, idempotency_scope="gate-decision", idempotency_key=f"{idempotency_key}:decision"
        )
        if not isinstance(decision, outcome.Success):
            return GateResult(decision, rec.event_id, None)
        if expected_status_event != self._status_head(subject):
            raise StoreRefusal("F-GAT-NOT-ATOMIC", "the expected predecessor of the status history is not current")
        applied = self.log.append(
            "status-applied",
            {
                "subject": subject,
                "from": request["from"],
                "to": request["to"],
                "decision_event": rec.event_id,
                "predecessor_status_event": expected_status_event,
            },
            idempotency_scope="status-transition",
            idempotency_key=idempotency_key,
        )
        if applied.duplicate:
            raise StoreRefusal("F-GAT-NOT-ATOMIC", "this transition was already applied under the same idempotency key")
        return GateResult(decision, rec.event_id, applied.event_id)

    def produce_evidence(self, *_: object) -> None:
        """The gate produces no evidence, judges no fidelity, signs nothing and publishes nothing."""
        raise StoreRefusal(
            "F-GAT-GATE-OVERREACH", "the gate does not produce evidence, judge fidelity, sign or publish"
        )

    sign = produce_evidence
    publish = produce_evidence
    judge_fidelity = produce_evidence


def _wire(o: outcome.Outcome) -> dict[str, Any]:
    d: dict[str, Any] = {"tag": o.tag}
    for k in ("value", "code", "detail", "reason", "budget", "witness"):
        if hasattr(o, k):
            v = getattr(o, k)
            d[k] = v if k == "value" else str(v)
    return jcs.parse(jcs.canonical(d))  # type: ignore[return-value]


class RollbackController:
    """Restores a previously authorised bundle; holds its own credential, distinct from the promotion authority."""

    def __init__(self, authority: CapabilityAuthority, name: str, log: EventLog) -> None:
        self.authority = authority
        self.name = name
        self.log = log

    @implements("GM-PRM-030", "GM-PRM-035", "GM-PRM-026")
    def restore(self, cap: Capability | None, requester: str, bundle: dict[str, Any], failing_module: str) -> str:
        """Restore a bundle; a failing module cannot roll itself back, and a bundle needs an inverse or a plan."""
        self.authority.require(cap, "roll_back", self.name)
        if requester == failing_module:
            raise StoreRefusal("F-SLF-FAILURE-SELF-ABSOLVED", "a failing module does not select its own predecessor")
        if not bundle.get("migration_inverse") and not bundle.get("restore_plan"):
            raise StoreRefusal("F-GAT-NOT-ATOMIC", "a rollback bundle carries a migration inverse or a restore plan")
        rec = self.log.append(
            "rollback",
            {"subject": bundle.get("bundle_id"), "bundle": bundle, "by": self.name},
            idempotency_scope="rollback",
            idempotency_key=str(bundle.get("bundle_id")),
        )
        return rec.event_id
