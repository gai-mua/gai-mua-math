"""Novelty levels and non-triviality, claimed only with evidence (M4-6; M4-PLAN §1.12, D49).

A claim is a level of N0–N7 with the evidence §1.12 asks for; `assess` keeps a level only when its evidence is
present and in the right form, and otherwise lowers the claim to the highest level that is supported.

The levels are internal: they say what the engine's own records support (a certified language gap, an admitted
structure, a raised level). They are not novelty claims in the sense of Chapter 76. An assessment names the dimension
it concerns (`[GM-RMD-049]`: statement, proof, method, application or formulation) and carries the analyzer status of
the object, which is `novelty-unresolved` until an external adjudication (`[GM-RMD-057]`); a published statement takes
one of the four permitted forms of §76.4 (`GaiMua.Duplication.publish`).

| Level | Evidence required (keys of `Evidence`) |
|---|---|
| N0 reproduction | `value_key` equal to a registered object's, or a kernel-proved equivalence |
| N1 combination | `term` and `removed_obstruction` (the digest of a certified obstruction the object removed) |
| N2 generalization | `template`, `worlds` (at least two), `preservation_theorem`, `admission` |
| N3 language leap | `language_gap` (digest of a certified language gap), `acceptance` (the kernel's verdict) |
| N4 new structure | `structure_decl` (Lean `structure`, `inductive` or `class`), `admission`, `model` |
| N5 level raised | `raise_kind` (a kind of §1.12), `descent_compatible` (lowered, it is the original) |
| N6 unification | `instances` (two worlds or paradigms admitted as instances), `transport_theorem`, `new_judgment` |
| N7 theory | `soundness_metatheorem` and `uses` (later research lines that used it, at least two) |

The non-triviality criteria NT-1…NT-7 are recorded beside the levels when their evidence is present (`NT-1`
irreducible: a language gap; `NT-3` non-degenerate: a model of size at least two or a nonzero value; `NT-4`
consequence strength: the number of certified obstructions removed; `NT-5` compression: the receipts a template
explains; `NT-6` separating power: a certified pair the object separates; `NT-7` depth: the budget within which it was
neither proved nor refuted by the library). `NT-2` (a separating model) is recorded only with a model.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Final, cast

from gaimua.trace import implements

LEVELS: Final = ("N0", "N1", "N2", "N3", "N4", "N5", "N6", "N7")
RAISE_KINDS: Final = ("categorical", "relative", "dimension", "uniform")
DIMENSIONS: Final = ("statement", "proof", "method", "application", "formulation")
DIGEST_LEN: Final = 64

Evidence = dict[str, Any]


def _digest(x: Any) -> bool:
    return isinstance(x, str) and len(x) == DIGEST_LEN


def _accepting(x: Any) -> bool:
    return isinstance(x, dict) and cast(dict[str, Any], x).get("tag") == "Success"


def _items(x: Any) -> list[Any]:
    return list(cast(list[Any], x)) if isinstance(x, list) else []


def _supported(level: str, ev: Evidence) -> bool:
    if level == "N0":
        return bool(ev.get("value_key")) or _accepting(ev.get("equivalence"))
    if level == "N1":
        return bool(ev.get("term")) and _digest(ev.get("removed_obstruction"))
    if level == "N2":
        worlds = _items(ev.get("worlds"))
        return (
            bool(ev.get("template"))
            and len(set(worlds)) >= 2
            and bool(ev.get("preservation_theorem"))
            and bool(ev.get("admission"))
        )
    if level == "N3":
        return _digest(ev.get("language_gap")) and _accepting(ev.get("acceptance"))
    if level == "N4":
        decl = str(ev.get("structure_decl") or "")
        return (
            decl.split(" ", 1)[0] in ("structure", "inductive", "class")
            and bool(ev.get("admission"))
            and bool(ev.get("model"))
        )
    if level == "N5":
        return ev.get("raise_kind") in RAISE_KINDS and ev.get("descent_compatible") is True
    if level == "N6":
        return (
            len(_items(ev.get("instances"))) >= 2 and bool(ev.get("transport_theorem")) and bool(ev.get("new_judgment"))
        )
    if level == "N7":
        return bool(ev.get("soundness_metatheorem")) and len(_items(ev.get("uses"))) >= 2
    return False


def _nontriviality(ev: Evidence) -> dict[str, Any]:
    nt: dict[str, Any] = {}
    if _digest(ev.get("language_gap")):
        nt["NT-1"] = "irreducible: certified language gap"
    if ev.get("separating_model"):
        nt["NT-2"] = ev["separating_model"]
    if ev.get("model_size", 0) >= 2 or ev.get("nonzero") is True:
        nt["NT-3"] = "non-degenerate"
    if ev.get("obstructions_removed"):
        nt["NT-4"] = int(ev["obstructions_removed"])
    if ev.get("receipts_explained"):
        nt["NT-5"] = int(ev["receipts_explained"])
    if _digest(ev.get("separated_pair")):
        nt["NT-6"] = ev["separated_pair"]
    if ev.get("open_within_budget"):
        nt["NT-7"] = ev["open_within_budget"]
    return nt


@dataclass(slots=True)
class Assessment:
    """The levels kept, the levels lowered, the non-triviality record, and the external standing."""

    kept: list[str] = field(default_factory=list[str])
    lowered: list[str] = field(default_factory=list[str])
    highest: str = ""
    nontriviality: dict[str, Any] = field(default_factory=dict[str, Any])
    dimension: str = "formulation"
    analyzer_status: str = "novelty-unresolved"

    def record(self) -> dict[str, Any]:
        """The record stored with an Aha event or a promoted object."""
        return {
            "levels": self.kept,
            "lowered": self.lowered,
            "highest": self.highest,
            "nontriviality": self.nontriviality,
            "dimension": self.dimension,
            "analyzer_status": self.analyzer_status,
            "published_form": "novelty-unresolved-pending-review",
        }


@implements("GM-TGD-006")
def assess(claimed: list[str], ev: Evidence, dimension: str = "formulation") -> Assessment:
    """Keep the claimed levels whose evidence is present; lower the others; record non-triviality."""
    if dimension not in DIMENSIONS:
        raise ValueError(f"not a novelty dimension of §76.2: {dimension}")
    a = Assessment(dimension=dimension)
    for lv in claimed:
        if lv not in LEVELS:
            raise ValueError(f"not a novelty level: {lv}")
        (a.kept if _supported(lv, ev) else a.lowered).append(lv)
    if not a.kept and _supported("N1", ev):
        a.kept.append("N1")
    a.kept.sort(key=LEVELS.index)
    a.highest = a.kept[-1] if a.kept else "N0"
    a.nontriviality = _nontriviality(ev)
    return a
