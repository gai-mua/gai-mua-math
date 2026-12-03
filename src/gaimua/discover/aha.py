"""The Aha ledger (M4-7 record, used from M4-3 on; M4-PLAN §1.8).

An **Aha event** is a certified obstruction that a later accepted object removed: the obstruction (its digest and
kind), the object that removed it, the theorem that makes the removal sound, the round, and the run. Two types are
counted apart and never mixed:

* **generated** — the object came out of the generation space of the obstruction's kind (an action the gate
  authorized, `gaimua.discover.trigger.Gate`), built from the operators and terms the engine had;
* **invented** — the obstruction removed is a certified *language gap* (`GaiMua.Discover.language_gap_sound`): no
  term of the engine's language up to its bound reaches the target, so the library could not remove it; and the
  resolving object comes from an operator the engine formed itself (anti-unification of its own receipts, forged and
  admitted as a Lean world declaration with its algebraicity theorem, promoted) after the language was fixed.
  A removal by a promoted operator of an obstruction the language could also remove is *generated*, with the
  operator named as its source.

Both types are the system's own: the proposer of every object is a component of GAI-MUA (the generation search, the
invention loop, the local model). Proposals of the session model (the emergence layer of D44) are recorded with type
`session` and are not counted as the system's emergence (D48).

**The ledger as an R1 record** (M4-7, `[GM-TGD-011]`). Every event carries the layer that made its creative step
(`attribution`, D50), its language layer `k`, the certificate of the language gap it closed (invented events), its
claimed novelty levels with their evidence, and its parent. With a kernel connection, the ledger submits every event
to `aha_admit` (`GaiMua.Discover.Aha.admitEvent`) before it is appended, and stores the novelty vector the kernel kept;
the whole ledger replays through `aha_ledger` (its DAG and the system's counts, session never counted).
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any, Literal, cast

from gaimua.store.eventlog import EventLog, EventReceipt
from gaimua.trace import implements

AhaType = Literal["generated", "invented", "session"]
Call = Callable[[str, dict[str, Any]], dict[str, Any]]


class AhaRefusal(ValueError):
    """An event the Aha ledger refuses."""

    def __init__(self, detail: str, code: str = "F-TGD-AHA-UNGROUNDED") -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code


@dataclass(frozen=True, slots=True)
class Aha:
    """One Aha event."""

    type: AhaType
    run: str
    round: int
    obstruction: str
    obstruction_kind: str
    action: str
    resolving_object: str
    theorem: str
    verdict: dict[str, Any]
    source: str = "language"
    novelty: dict[str, Any] = field(default_factory=dict[str, Any])
    parent: str = ""
    attribution: str = ""
    layer: int = 0
    gap_certificate: str = ""
    claimed: tuple[str, ...] = ()
    evidence: dict[str, Any] = field(default_factory=dict[str, Any])

    @property
    def id(self) -> str:
        """The event's identity in the ledger: its run and the obstruction it removed."""
        return f"{self.run}:{self.obstruction}"

    def wire(self) -> dict[str, Any]:
        """The event as `aha_admit` reads it."""
        return {
            "id": self.id,
            "type": self.type,
            "obstruction": self.obstruction,
            "kind": self.obstruction_kind,
            "verdict": str(self.verdict.get("tag") or ""),
            "source": self.source,
            "attribution": self.attribution,
            "claimed": list(self.claimed),
            "layer": self.layer,
            "gap_certificate": self.gap_certificate,
            "parent": self.parent,
        }


@implements("GM-TGD-006", "GM-TGD-011")
class AhaLedger:
    """Append-only; one event per (run, obstruction), generated and invented counted apart."""

    KIND = "discover.aha"

    def __init__(self, log: EventLog, call: Call | None = None) -> None:
        self.log = log
        self.call = call

    def _events(self) -> list[dict[str, Any]]:
        return [cast(dict[str, Any], e["payload"]) for e in self.log.events() if e["kind"] == self.KIND]

    def admit(self, a: Aha) -> EventReceipt:
        """Record an event whose obstruction was certified and whose removal the kernel accepted.

        With a kernel connection, the event is first judged by `aha_admit`; a refusal raises `AhaRefusal` with the
        kernel's code and nothing is appended.
        """
        if not a.obstruction or len(a.obstruction) != 64:
            raise AhaRefusal("an Aha event names the digest of the certified obstruction it removed")
        if a.verdict.get("tag") != "Success":
            raise AhaRefusal("an Aha event carries the kernel's accepting verdict on the removal")
        kept: list[str] | None = None
        if self.call is not None:
            prior = [{"id": str(p.get("id", "")), "layer": int(p.get("layer", 0))} for p in self._events()]
            out = cast(
                dict[str, Any],
                self.call(
                    "judge", {"judgment": "aha_admit", "prior": prior, "evidence": a.evidence, "event": a.wire()}
                ).get("outcome")
                or {},
            )
            if out.get("tag") != "Success":
                raise AhaRefusal(str(out.get("detail")), str(out.get("code")))
            kept = [str(x) for x in cast(list[Any], cast(dict[str, Any], out.get("value") or {}).get("novelty") or [])]
        payload = {
            "id": a.id,
            "attribution": a.attribution,
            "layer": a.layer,
            "gap_certificate": a.gap_certificate,
            "claimed": list(a.claimed),
            "evidence": a.evidence,
            "levels": kept,
            "type": a.type,
            "run": a.run,
            "round": a.round,
            "obstruction": a.obstruction,
            "obstruction_kind": a.obstruction_kind,
            "action": a.action,
            "resolving_object": a.resolving_object,
            "theorem": a.theorem,
            "verdict": a.verdict,
            "source": a.source,
            "novelty": a.novelty,
            "parent": a.parent,
        }
        return self.log.append(
            self.KIND, payload, idempotency_scope=self.KIND, idempotency_key=f"{a.run}:{a.obstruction}"
        )

    def counts(self) -> dict[str, int]:
        """Events by type."""
        out = {"generated": 0, "invented": 0, "session": 0}
        for e in self.log.events():
            if e["kind"] == self.KIND:
                out[str(e["payload"]["type"])] += 1
        return out

    def replay(self) -> dict[str, Any]:
        """The whole ledger replayed by the kernel (`aha_ledger`): every event again, its DAG, the system's counts."""
        if self.call is None:
            raise AhaRefusal("a replay needs the kernel")
        events: list[dict[str, Any]] = [
            {
                "evidence": p.get("evidence") or {},
                "event": {
                    "id": p.get("id") or f"{p['run']}:{p['obstruction']}",
                    "type": p["type"],
                    "obstruction": p["obstruction"],
                    "kind": p["obstruction_kind"],
                    "verdict": str(cast(dict[str, Any], p.get("verdict") or {}).get("tag") or ""),
                    "source": p.get("source", ""),
                    "attribution": p.get("attribution", ""),
                    "claimed": p.get("claimed") or [],
                    "layer": int(p.get("layer", 0)),
                    "gap_certificate": p.get("gap_certificate", ""),
                    "parent": p.get("parent", ""),
                },
            }
            for p in self._events()
        ]
        return cast(
            dict[str, Any], self.call("judge", {"judgment": "aha_ledger", "events": events}).get("outcome") or {}
        )
