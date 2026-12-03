"""The promotion gate of the invention loop, its registry, and the conjecture value order.

M4-6 (M4-PLAN §1.6, §1.12, §1.13 C4; `[GM-TGD-007]`–`[GM-TGD-009]`). Every decision here is the kernel's
(`prm_*`, `GaiMua.Discover.Promote`); this module assembles requests and keeps the append-only log the kernel judged.

* **Novelty** (`prm_claim`): the claimed levels are lowered to the levels the evidence supports; only the kept levels
  are published, and external novelty is never claimed (status Q is the author's, after online checking).
* **The gate** (`prm_gate`): an invented object — an operator, a stand-in, a lemma, a remedy or a skeleton family —
  enters the registry only through the gate: an untrusted target (Problem 11, `GaiMua.Inert.target`), the kernel's
  receipt of its obligation, its world admission, its support, its novelty vector, its reward record of eight
  coordinates in canonical order, robust non-domination by every active entry of the same kind and role on the
  required coordinates, and the exact current head (`gate_sound`).
* **The registry** (`prm_promote`, `prm_rollback`, `prm_lineage`): one append-only log; every promotion binds its
  predecessor head and its parents (earlier entries), every rollback restores the recorded predecessor by appending,
  and the lineage is a DAG by the rank witness of Chapter 55 (`lineage_acyclic`). The active entries are the chain
  from the head back through the predecessors.
* **The conjecture order** (`prm_order`, `prm_efficacy`, `prm_relevance`): survival, kernel-checked conditional
  efficacy, target relevance propagated back over the implication graph, unity, depth, novelty, simplicity, compared
  lexicographically; an investigation order, never a status.

The registry is an untrusted module: what it holds changes which candidates the generation search, the stand-in
search and the premise proposer try first, never a status; the kernel judges every candidate they propose.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any, Final, cast

from gaimua.store.eventlog import EventLog, EventReceipt
from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]

COORDS: Final = (
    "r_proof", "r_process", "r_counter", "r_calibration", "r_novelty", "r_cost", "r_compatibility", "r_safety",
)  # fmt: skip
REQUIRED: Final = ("r_proof", "r_novelty", "r_compatibility", "r_cost")
TRUSTED: Final = ("lean-kernel", "GaiMua.Core", "GaiMua.Engine.Server", "gaimua.store", "gaimua.kernel_client")
TARGETS: Final = {
    "operator": "discover.operators",
    "stand-in": "discover.stand-ins",
    "lemma": "attack.premise-index",
    "remedy": "discover.remedies",
    "skeleton-family": "method.skeleton-families",
}
GENESIS: Final = "genesis"


class PromotionError(RuntimeError):
    """A registry operation the kernel refused although the gate had admitted it (an inconsistency, never routine)."""


def _outcome(rep: dict[str, Any]) -> dict[str, Any]:
    return cast(dict[str, Any], rep.get("outcome") or {})


def _judge(call: Call, judgment: str, **params: Any) -> dict[str, Any]:
    return _outcome(call("judge", {"judgment": judgment, **params}))


def _ok(out: dict[str, Any]) -> bool:
    return out.get("tag") == "Success"


def _value(out: dict[str, Any]) -> dict[str, Any]:
    return cast(dict[str, Any], out.get("value") or {})


def level_index(level: str | None) -> int:
    """`N3` → 3; no level → 0."""
    return int(level[1:]) if level else 0


@implements("GM-TGD-008")
def reward(*, proved: bool, novelty_top: int, support: int, cost: int, safe: bool) -> list[dict[str, Any]]:
    """The eight-coordinate reward record of an invented object, in canonical order, each value typed.

    Proof is grounded by the kernel's receipt; novelty by the kept level; compatibility by the number of worlds whose
    receipts the object explains; cost by the metered kernel calls of its obligation; safety by the gate's own check
    of an untrusted target. Process, refutation and calibration have no evidence for an invented object and are
    reported as unknown or inapplicable, never as zero.
    """
    values: dict[str, dict[str, Any]] = {
        "r_proof": {"exact": 1} if proved else {"failure": "no kernel receipt of the obligation"},
        "r_process": {"unknown": "no checked intermediate progress is recorded for an invented object"},
        "r_counter": {"inapplicable": "an invented object has no refutation target"},
        "r_calibration": {"inapplicable": "no forecast is made"},
        "r_novelty": {"exact": novelty_top},
        "r_cost": {"exact": cost},
        "r_compatibility": {"exact": support},
        "r_safety": {"exact": 1 if safe else 0},
    }
    return [{"coord": c, "value": values[c]} for c in COORDS]


@dataclass(slots=True)
class Entry:
    """A candidate for the registry.

    `role` is what it competes for: active entries of the same kind and role are its competitors. `evidence` holds
    the fields of `GaiMua.Discover.Promote.Evidence` (snake case).
    """

    id: str
    kind: str
    role: str
    obligation: str
    admitted: bool
    worlds: list[str]
    claimed: list[str]
    evidence: dict[str, Any]
    cost: int
    parents: list[str] = field(default_factory=list[str])
    payload: dict[str, Any] = field(default_factory=dict[str, Any])


@dataclass(slots=True)
class Decision:
    """The outcome of a promotion or a rollback: what the kernel admitted, or its refusal."""

    admitted: bool
    id: str
    novelty: list[str] = field(default_factory=list[str])
    top: str | None = None
    refusal: dict[str, Any] | None = None
    receipt: EventReceipt | None = None


@implements("GM-TGD-007", "GM-TGD-008")
class Registry:
    """The append-only registry of invented objects, every entry admitted by the kernel's gate."""

    KIND = "discover.registry"

    def __init__(self, log: EventLog, call: Call, trusted: tuple[str, ...] = TRUSTED) -> None:
        self.log = log
        self.call = call
        self.trusted = trusted

    def records(self) -> list[dict[str, Any]]:
        """The payloads of the registry's events, in order."""
        return [cast(dict[str, Any], e["payload"]) for e in self.log.events() if e["kind"] == self.KIND]

    def events(self) -> list[dict[str, Any]]:
        """The registry log as the kernel reads it."""
        return [cast(dict[str, Any], r["event"]) for r in self.records()]

    def head(self) -> str:
        """The active head, as the kernel computes it."""
        out = _judge(self.call, "prm_head", log=self.events())
        if not _ok(out):
            raise PromotionError(f"the registry log does not parse: {out}")
        return str(_value(out)["head"])

    def active(self, kind: str | None = None, role: str | None = None) -> list[dict[str, Any]]:
        """The active entries: the chain from the head back through the recorded predecessors, oldest first."""
        promoted = {str(r["event"]["promote"]): r for r in self.records() if "promote" in r["event"]}
        chain: list[dict[str, Any]] = []
        h = self.head()
        while h != GENESIS:
            r = promoted[h]
            chain.append(r)
            h = str(r["event"]["predecessor"])
        chain.reverse()
        return [r for r in chain if (kind is None or r["kind"] == kind) and (role is None or r["role"] == role)]

    def novelty(self, e: Entry) -> tuple[list[str], str | None]:
        """The claimed levels the evidence keeps (`prm_claim`), and the highest of them."""
        out = _judge(self.call, "prm_claim", evidence=e.evidence, claimed=e.claimed, published=[], external="")
        if not _ok(out):
            raise PromotionError(f"the novelty claim of {e.id} does not parse: {out}")
        v = _value(out)
        return [str(x) for x in cast(list[Any], v.get("kept") or [])], cast(str | None, v.get("top"))

    def promote(self, e: Entry) -> Decision:
        """Judge the entry at the gate; on admission, append it to the log through `prm_promote`, lineage checked."""
        kept, top = self.novelty(e)
        rec = reward(
            proved=e.obligation == "Success",
            novelty_top=level_index(top),
            support=len(set(e.worlds)),
            cost=e.cost,
            safe=True,
        )
        competitors = [r["reward"] for r in self.active(e.kind, e.role)]
        head = self.head()
        request = {
            "kind": e.kind,
            "target": TARGETS.get(e.kind, e.kind),
            "obligation": e.obligation,
            "admitted": e.admitted,
            "worlds": len(set(e.worlds)),
            "claimed": e.claimed,
            "published": kept,
            "reward": rec,
            "head": head,
            "predecessor": head,
        }
        g = _judge(
            self.call,
            "prm_gate",
            trusted=list(self.trusted),
            required=list(REQUIRED),
            evidence=e.evidence,
            competitors=competitors,
            request=request,
        )
        if not _ok(g):
            return Decision(admitted=False, id=e.id, novelty=kept, top=top, refusal=g)
        log = self.events()
        p = _judge(self.call, "prm_promote", log=log, entry_id=e.id, parents=e.parents, predecessor=head)
        if not _ok(p):
            return Decision(admitted=False, id=e.id, novelty=kept, top=top, refusal=p)
        new_log = cast(list[dict[str, Any]], _value(p)["log"])
        lin = _judge(self.call, "prm_lineage", log=new_log)
        if not _ok(lin):
            return Decision(admitted=False, id=e.id, novelty=kept, top=top, refusal=lin)
        payload = {
            "event": new_log[-1],
            "kind": e.kind,
            "role": e.role,
            "worlds": sorted(set(e.worlds)),
            "novelty": kept,
            "top": top,
            "reward": rec,
            "gate": _value(g),
            "lineage": _value(lin),
            "entry": e.payload,
        }
        rcpt = self.log.append(self.KIND, payload, idempotency_scope=self.KIND, idempotency_key=f"promote:{e.id}")
        return Decision(admitted=True, id=e.id, novelty=kept, top=top, receipt=rcpt)

    def rollback(self, id_: str, reason: str) -> Decision:
        """Roll the head back to its recorded predecessor (`prm_rollback`), appending; the history stays."""
        out = _judge(self.call, "prm_rollback", log=self.events(), entry_id=id_)
        if not _ok(out):
            return Decision(admitted=False, id=id_, refusal=out)
        ev = cast(list[dict[str, Any]], _value(out)["log"])[-1]
        n = sum(1 for r in self.records() if "rollback" in r["event"])
        payload = {"event": ev, "kind": "rollback", "role": "", "reason": reason}
        rcpt = self.log.append(self.KIND, payload, idempotency_scope=self.KIND, idempotency_key=f"rollback:{id_}:{n}")
        return Decision(admitted=True, id=id_, receipt=rcpt)

    def dag(self) -> dict[str, Any]:
        """The lineage DAG of the whole log (rolled-back entries included), with the kernel's acyclicity verdict."""
        events = self.events()
        nodes = [str(ev["promote"]) for ev in events if "promote" in ev]
        edges = [{"from": p, "to": str(ev["promote"])} for ev in events if "promote" in ev for p in ev["parents"]]
        lin = _judge(self.call, "prm_lineage", log=events)
        return {"nodes": nodes, "edges": edges, "acyclic": _ok(lin), "head": self.head()}


@implements("GM-TGD-008")
def lemmas_of(reg: Registry) -> Callable[[], list[tuple[str, str]]]:
    """The active promoted lemmas, as (statement, proof) pairs, for the premise proposer."""

    def source() -> list[tuple[str, str]]:
        return [(str(r["entry"]["statement"]), str(r["entry"]["proof"])) for r in reg.active("lemma")]

    return source


@implements("GM-TGD-008")
def promote_family(reg: Registry, family: str, sound: tuple[str, str], uses: list[str], cost: int) -> Decision:
    """A skeleton family at the gate, its soundness statement checked by the kernel (`check`).

    N7 is claimed with the soundness metatheorem and the research lines that used it. `sound` is (statement, proof).
    """
    stmt, proof = sound
    chk = reg.call("check", {"statement": stmt, "proof": proof, "heartbeats": 800000})
    tag = str(cast(dict[str, Any], chk.get("outcome") or {}).get("tag") or "")
    return reg.promote(
        Entry(
            id=f"family:{family}",
            kind="skeleton-family",
            role=f"family/{family}",
            obligation=tag,
            admitted=tag == "Success",
            worlds=sorted(set(uses)),
            claimed=["N7"],
            evidence={"soundness_metatheorem": stmt if tag == "Success" else "", "uses": len(set(uses))},
            cost=cost,
            payload={"family": family, "statement": stmt, "proof": proof, "uses": uses},
        )
    )


def families(reg: Registry) -> list[str]:
    """The active promoted skeleton families (routes the portfolio may add)."""
    return [str(r["entry"]["family"]) for r in reg.active("skeleton-family")]


# ------------------------------------------------------------------------------------------ the conjecture order


@dataclass(slots=True)
class ValueKey:
    """The seven coordinates of §1.13 C4 for one conjecture, with the implications behind its efficacy."""

    id: str
    survived: bool
    implications: list[dict[str, str]]
    relevance: int
    unity: int
    depth: int
    novelty: int
    length: int


@implements("GM-TGD-009")
def efficacy(call: Call, implications: list[dict[str, str]]) -> int:
    """The implications the kernel checked (`prm_efficacy`): `{"implication", "outcome"}`, outcome `Success`."""
    out = _judge(call, "prm_efficacy", implications=implications)
    return int(_value(out).get("efficacy") or 0)


@implements("GM-TGD-009")
def relevance(call: Call, edges: list[tuple[str, str]], weights: dict[str, int], conjecture: str) -> int:
    """Target relevance: the weights reachable from the conjecture, each once (`prm_relevance`)."""
    out = _judge(
        call,
        "prm_relevance",
        edges=[{"from": a, "to": b} for a, b in edges],
        weights=[{"id": k, "weight": w} for k, w in weights.items()],
        conjecture=conjecture,
    )
    return int(_value(out).get("relevance") or 0)


@implements("GM-TGD-009")
def order(call: Call, keys: list[ValueKey]) -> list[str]:
    """The investigation order of the portfolio (`prm_order`); only kernel-checked implications are counted."""
    counted = [i for k in keys for i in k.implications if i.get("outcome") == "Success"]
    out = _judge(
        call,
        "prm_order",
        reading="investigation",
        counted=counted,
        keys=[
            {
                "id": k.id,
                "survived": k.survived,
                "efficacy": sum(1 for i in k.implications if i.get("outcome") == "Success"),
                "relevance": k.relevance,
                "unity": k.unity,
                "depth": k.depth,
                "novelty": k.novelty,
                "length": k.length,
            }
            for k in keys
        ],
    )
    if not _ok(out):
        raise PromotionError(f"the order was refused: {out}")
    return [str(x) for x in _value(out)["order"]]
