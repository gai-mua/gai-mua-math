"""The event ledger (`[GM-RUN-002]`, `[GM-KER-035]`, `[GM-PRM-028]`, `[GM-PRM-029]`, `[GM-PRM-035]`, `[GM-ART-069]`).

An event is appended under an idempotency scope and key; a second delivery under the same pair has no second effect
and returns the receipt of the first, and the ledger never claims exactly-once transport. A protected append names
the event it expects to follow (compare-and-append); a stale expectation is refused. Every event records the
committed frontier it was applied at. Events are committed into Merkle checkpoints over their canonical bytes, with
inclusion and consistency proofs. The ledger has no update and no delete.
"""

from __future__ import annotations

import os
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Final

from gaimua.canon import frame, jcs
from gaimua.store import StoreRefusal, merkle
from gaimua.trace import implements

EVENT_DOMAIN: Final = "GAI-MUA/JCS/EDGE-RECORD/v1"
EVENT_SCHEMA: Final = "gaimua.ledger-event/v1"
GENESIS: Final = "genesis"


@dataclass(frozen=True, slots=True)
class EventReceipt:
    """The receipt of an append: the event identity, its position, and whether this delivery was a duplicate."""

    event_id: str
    seq: int
    frontier: str
    duplicate: bool
    delivery: str = "at-least-once, deduplicated by idempotency scope and key"


@dataclass(frozen=True, slots=True)
class Checkpoint:
    """A Merkle checkpoint over the first `size` events."""

    size: int
    root: bytes


class EventLog:
    """An append-only ledger in one JSON-lines file."""

    def __init__(self, path: Path) -> None:
        self.path = path
        self._events: list[dict[str, Any]] = []
        self._keys: dict[tuple[str, str], int] = {}
        if path.exists():
            for line in path.read_text(encoding="utf-8").splitlines():
                if line.strip():
                    self._index(jcs.parse(line))  # type: ignore[arg-type]

    def _index(self, ev: dict[str, Any]) -> None:
        self._keys[(ev["idempotency_scope"], ev["idempotency_key"])] = len(self._events)
        self._events.append(ev)

    @property
    def head(self) -> str:
        """The identity of the last event, or `genesis`."""
        return self._events[-1]["event_id"] if self._events else GENESIS

    def __len__(self) -> int:
        return len(self._events)

    def events(self) -> list[dict[str, Any]]:
        """A copy of every event, in order."""
        return [dict(e) for e in self._events]

    @staticmethod
    def event_id(body: dict[str, Any]) -> str:
        """The content address of an event body."""
        return frame.digest(EVENT_DOMAIN, EVENT_SCHEMA, b"", frame.JCS, jcs.canonical_bytes(body)).hex

    @implements("GM-RUN-002", "GM-KER-035", "GM-PRM-028", "GM-PRM-029", "GM-PRM-035")
    def append(
        self,
        kind: str,
        payload: dict[str, Any],
        *,
        idempotency_scope: str,
        idempotency_key: str,
        expected_predecessor: str | None = None,
    ) -> EventReceipt:
        """Append one event; see the module documentation for the three rules."""
        if not idempotency_scope or not idempotency_key:
            raise StoreRefusal("F-GAT-NOT-ATOMIC", "an event envelope carries its idempotency scope and key")
        seen = self._keys.get((idempotency_scope, idempotency_key))
        if seen is not None:
            ev = self._events[seen]
            if ev["kind"] != kind or jcs.canonical(ev["payload"]) != jcs.canonical(payload):
                raise StoreRefusal("F-GAT-NOT-ATOMIC", "an idempotency key was reused for a different event")
            return EventReceipt(str(ev["event_id"]), int(ev["seq"]), str(ev["frontier"]), duplicate=True)
        if expected_predecessor is not None and expected_predecessor != self.head:
            raise StoreRefusal(
                "F-GAT-NOT-ATOMIC",
                f"compare-and-append: expected predecessor {expected_predecessor} is not current ({self.head})",
            )
        body: dict[str, Any] = {
            "seq": len(self._events),
            "kind": kind,
            "payload": payload,
            "predecessor": self.head,
            "frontier": self.head,
            "idempotency_scope": idempotency_scope,
            "idempotency_key": idempotency_key,
        }
        ev = {**body, "event_id": self.event_id(body)}
        self.path.parent.mkdir(parents=True, exist_ok=True)
        with self.path.open("a", encoding="utf-8", newline="\n") as f:
            f.write(jcs.canonical(ev) + "\n")
            f.flush()
            os.fsync(f.fileno())
        self._index(ev)
        return EventReceipt(str(ev["event_id"]), int(body["seq"]), str(ev["frontier"]), duplicate=False)

    def erase(self, event_id: str) -> None:
        """There is no erasure: the ledger is append-only (`[GM-PRM-035]`, `[GM-CAP-004]`)."""
        raise StoreRefusal("F-GAT-NOT-ATOMIC", f"the ledger is append-only; {event_id} cannot be erased")

    # ------------------------------------------------------------------------------------------------ Merkle
    def leaves(self, size: int | None = None) -> list[bytes]:
        """The canonical bytes of the first `size` events, the leaves of the checkpoint tree."""
        evs = self._events if size is None else self._events[:size]
        return [jcs.canonical_bytes(e) for e in evs]

    @implements("GM-ART-069")
    def checkpoint(self) -> Checkpoint:
        """A checkpoint over every event so far."""
        return Checkpoint(len(self._events), merkle.root(self.leaves()))

    def inclusion(self, seq: int, size: int) -> list[bytes]:
        """The inclusion proof of event `seq` in the checkpoint of `size` events."""
        return merkle.inclusion_proof(seq, self.leaves(size))

    def consistency(self, first: int, second: int) -> list[bytes]:
        """The consistency proof between two checkpoints."""
        return merkle.consistency_proof(first, self.leaves(second))

    def verify_chain(self) -> bool:
        """Every event's identity is recomputed and every predecessor link holds."""
        prev = GENESIS
        for i, ev in enumerate(self._events):
            body = {k: v for k, v in ev.items() if k != "event_id"}
            if ev["seq"] != i or ev["predecessor"] != prev or self.event_id(body) != ev["event_id"]:
                return False
            prev = ev["event_id"]
        return True
