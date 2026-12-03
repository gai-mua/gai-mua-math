"""The content-addressed artifact store (Chapter 20; `[GM-ART-019]` to `[GM-ART-028]`, `[GM-ART-072]`).

`put` admits an envelope only if the Lean kernel judges it (`judge envelope`, intake): every field present, the
payload and record identities recomputed, the trace header complete, provenance edges by content address, and the
lifecycle at `DRAFTED` — intake never validates, seals or sets a status. A refused envelope is recorded with the
identity it was submitted under and nothing else happens; it is never repaired. The envelope bytes are immutable:
the lifecycle state is the last lifecycle event of the ledger, each transition judged by the kernel against the
artifact lifecycle, and sealing needs the provenance root's capability. Correction is by successor with a
supersession edge; retraction keeps the artifact and records its reason. There is no update and no delete.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any, Protocol

from gaimua import outcome
from gaimua.canon import jcs
from gaimua.store import StoreRefusal
from gaimua.store.eventlog import EventLog
from gaimua.trace import implements


class Judge(Protocol):
    """What the store needs of the kernel: one judgment call."""

    def judge(self, judgment: str, **params: Any) -> outcome.Outcome:
        """Run a judgment of `GaiMua.Core` and return its outcome."""
        ...


class SealGuard(Protocol):
    """The capability check of the provenance root."""

    def require_seal(self, holder: str) -> None:
        """Raise unless `holder` holds the sealing capability."""
        ...


def _refuse(o: outcome.Outcome) -> StoreRefusal:
    if isinstance(o, outcome.Rejection):
        return StoreRefusal(o.code, o.detail)
    return StoreRefusal("F-ENV-FIELD-ABSENT", f"the kernel did not admit the envelope: {o}")


class ArtifactStore:
    """Envelopes under `root/objects`, lifecycle and provenance in the ledger `root/ledger.jsonl`."""

    def __init__(self, root: Path, kernel: Judge, seal_guard: SealGuard) -> None:
        self.root = root
        self.kernel = kernel
        self.seal_guard = seal_guard
        self.log = EventLog(root / "ledger.jsonl")
        (root / "objects").mkdir(parents=True, exist_ok=True)

    def _path(self, record_id: str) -> Path:
        return self.root / "objects" / f"{record_id}.json"

    @implements("GM-ART-019", "GM-ART-020", "GM-ART-027", "GM-ART-028", "GM-ART-072")
    def put(self, envelope: dict[str, Any]) -> str:
        """Admit an envelope at `DRAFTED`; return its record identity."""
        verdict = self.kernel.judge("envelope", subject=envelope, intake=True)
        rid = str(envelope.get("record_id", ""))
        if not isinstance(verdict, outcome.Success):
            self.log.append(
                "intake-refused",
                {"submitted_identity": rid, "refusal": str(verdict)},
                idempotency_scope="intake-refusal",
                idempotency_key=jcs.canonical({"rid": rid, "v": str(verdict)}),
            )
            raise _refuse(verdict)
        p = self._path(rid)
        if not p.exists():
            p.write_text(jcs.canonical(envelope), encoding="utf-8", newline="\n")
        self.log.append(
            "lifecycle",
            {"record_id": rid, "state": "DRAFTED"},
            idempotency_scope="lifecycle",
            idempotency_key=f"{rid}:DRAFTED",
        )
        return rid

    @implements("GM-ART-024")
    def get(self, record_id: str) -> dict[str, Any]:
        """The envelope as admitted, with its current lifecycle state."""
        p = self._path(record_id)
        if not p.exists():
            raise StoreRefusal("F-ENV-RETRACTED-DELETED", f"no artifact {record_id}")
        env = jcs.parse(p.read_text(encoding="utf-8"))
        assert isinstance(env, dict)
        return {**env, "lifecycle_state": self.state(record_id)}

    def state(self, record_id: str) -> str:
        """The lifecycle state: the last lifecycle event of the artifact."""
        st = ""
        for ev in self.log.events():
            if ev["kind"] == "lifecycle" and ev["payload"]["record_id"] == record_id:
                st = ev["payload"]["state"]
        return st

    def _transition(self, record_id: str, to: str, extra: dict[str, Any] | None = None) -> None:
        cur = self.state(record_id)
        verdict = self.kernel.judge("transition", machine="artifact", **{"from": cur, "to": to})
        if not isinstance(verdict, outcome.Success):
            raise _refuse(verdict)
        self.log.append(
            "lifecycle",
            {"record_id": record_id, "state": to, **(extra or {})},
            idempotency_scope="lifecycle",
            idempotency_key=f"{record_id}:{to}",
        )

    @implements("GM-ART-026")
    def validate(self, record_id: str) -> dict[str, str]:
        """Record structural validation; the report states that it bears on structure only."""
        self._transition(record_id, "VALIDATED")
        return {
            "record_id": record_id,
            "validation": "structural conformance only",
            "bears_on_content": "no",
            "bears_on_status": "no",
        }

    @implements("GM-ART-024")
    def seal(self, record_id: str, holder: str) -> None:
        """Seal; only the holder of the provenance root's sealing capability may."""
        self.seal_guard.require_seal(holder)
        self._transition(record_id, "SEALED")

    @implements("GM-ART-024", "GM-ART-025")
    def supersede(self, record_id: str, successor: dict[str, Any]) -> str:
        """Admit a successor with a supersession edge to `record_id`, and mark the predecessor superseded."""
        edges = successor.get("provenance_edges", [])
        if not any(e.get("edge_type") == "supersedes" and e.get("antecedent") == record_id for e in edges):
            raise StoreRefusal("F-ENV-SEALED-MUTATED", "a successor carries a supersession edge to its predecessor")
        new = self.put(successor)
        self._transition(record_id, "SUPERSEDED", {"successor": new})
        return new

    @implements("GM-ART-025")
    def retract(self, record_id: str, reason: str) -> None:
        """Retract; the artifact, its edges and the reason remain addressable."""
        if not reason:
            raise StoreRefusal("F-ENV-RETRACTED-DELETED", "a retraction records its reason")
        self._transition(record_id, "RETRACTED", {"reason": reason})

    @implements("GM-ART-024")
    def overwrite(self, record_id: str, _envelope: dict[str, Any]) -> None:
        """There is no in-place change of an artifact."""
        raise StoreRefusal("F-ENV-SEALED-MUTATED", f"{record_id} cannot be changed in place; admit a successor")

    @implements("GM-ART-025")
    def delete(self, record_id: str) -> None:
        """There is no deletion of an artifact."""
        raise StoreRefusal("F-ENV-RETRACTED-DELETED", f"{record_id} cannot be deleted; retract it")
