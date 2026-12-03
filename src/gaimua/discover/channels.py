"""Channel registry and acquisition (E84, plan v16.1 Y5; R-2, R-5): engine-general.

A **channel** is a way of knowing: a computation or a theorem that can decide some kind of leaf. It is registered
with
* `acts_on` — a predicate on a leaf (its kind and its attributes) saying whether the channel applies;
* `run(leaf, context)` — returns one of `{"decided": value, "reason", "status"}`, `{"residual": certificate}` (the
  channel cannot decide, with an explicit pair of models), `{"split": [...]}` (the channel says the leaf decomposes),
  or `{"nothing": why}`;
* `cost` — a prior cost; the strategist learns the realized cost and value.

`acquire(K, leaf, context, tried)` runs the cheapest applicable channel that was not tried on the leaf and applies its
result to the knowledge state. Channels never write knowledge directly: the knowledge layer decides whether a status
is knowledge (E, Lit, L-ext, E-conditional) or a condition.

The registry is populated by domain libraries (`register`). This module names no problem.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any

from gaimua.discover.knowledge import Knowledge, Leaf


@dataclass
class Channel:
    id: str
    acts_on: Callable[[Leaf, dict[str, Any]], bool]
    run: Callable[[Leaf, dict[str, Any]], dict[str, Any]]
    cost: float = 1.0
    library: str = ""
    stats: dict[str, Any] = field(default_factory=lambda: {"runs": 0, "decided": 0, "residual": 0, "nothing": 0})


_REG: dict[str, Channel] = {}
_MASK: set[str] = set()


def mask(ids: set[str]) -> None:
    """Withhold channels (a masked run: the engine must do without them)."""
    _MASK.clear()
    _MASK.update(ids)


def register(ch: Channel) -> None:
    _REG[ch.id] = ch


def registry() -> list[Channel]:
    return list(_REG.values())


def applicable(leaf: Leaf, ctx: dict[str, Any], tried: set[str]) -> list[Channel]:
    return sorted(
        [c for c in _REG.values() if c.id not in tried and c.id not in _MASK and c.acts_on(leaf, ctx)],
        key=lambda c: c.cost,
    )


def acquire(
    K: Knowledge, leaf_id: str, ctx: dict[str, Any], tried: set[str], channel: str | None = None
) -> dict[str, Any]:
    lf = K.leaves[leaf_id]
    cands = [c for c in applicable(lf, ctx, tried) if channel is None or c.id == channel]
    if not cands:
        return {"leaf": leaf_id, "channel": None, "outcome": "no channel"}
    ch = cands[0]
    ch.stats["runs"] += 1
    r = ch.run(lf, ctx)
    if "decided" in r:
        ch.stats["decided"] += 1
        rec = K.decide(leaf_id, r["decided"], r["reason"], r["status"], ch.id)
        return {
            "leaf": leaf_id,
            "channel": ch.id,
            "outcome": "decided",
            "value": r["decided"],
            "status": r["status"],
            "step": rec,
        }
    if "residual" in r:
        ch.stats["residual"] += 1
        rec = K.certify_residual(leaf_id, ch.id, r["residual"])
        return {"leaf": leaf_id, "channel": ch.id, "outcome": "residual", "step": rec}
    if "split" in r:
        return {"leaf": leaf_id, "channel": ch.id, "outcome": "split", "parts": r["split"]}
    ch.stats["nothing"] += 1
    lf.reasons.append({"channel": ch.id, "nothing": r.get("nothing", "")})
    return {"leaf": leaf_id, "channel": ch.id, "outcome": "nothing", "why": r.get("nothing", "")}


__all__ = ["Channel", "acquire", "applicable", "mask", "register", "registry"]
