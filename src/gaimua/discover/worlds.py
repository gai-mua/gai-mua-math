"""Lean-carried worlds on the orchestration side (M4-1; GM-TGD-001).

A `WorldSpec` is what is sent to the kernel's `world.admit`: declarations (by Lean source, or by reference to a
constant the library has), non-emptiness witnesses, obligations, the obligations an extension is made to reopen, and
the predecessor it extends. The kernel decides (`GaiMua.Discover.admit_sound`); this module builds the request and
reads the answer.

`method_worlds` migrates the worlds of the method calculus (M2.6): a world whose registry entries are certified by
Lean theorems becomes a world of references to those theorems, witnessed by its registered instance terms; a world
whose entries are literature or definitional only (`curve-over-F5`, `number-field-Q`) has no Lean declaration to
carry and is reported as such, to be given Lean declarations where a campaign needs it (M4-4, R-9).
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any, cast

from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]


@dataclass(frozen=True, slots=True)
class Decl:
    """One declaration of a world: Lean source of the given kind, or a reference to an existing constant."""

    name: str
    kind: str
    source: str = ""

    def wire(self) -> dict[str, str]:
        """The declaration as the kernel reads it."""
        d = {"name": self.name, "kind": self.kind}
        if self.kind != "reference":
            d["source"] = self.source
        return d


@dataclass(frozen=True, slots=True)
class Witness:
    """A term of a carrier (`_` lets the kernel infer the carrier from the term)."""

    carrier: str
    term: str


@dataclass(frozen=True, slots=True)
class Obligation:
    """A statement the world is asked to settle, with a proof to check."""

    name: str
    statement: str
    proof: str


@dataclass(frozen=True, slots=True)
class WorldSpec:
    """A world, as sent to `world.admit`."""

    name: str
    decls: tuple[Decl, ...]
    witnesses: tuple[Witness, ...]
    obligations: tuple[Obligation, ...] = ()
    reopens: tuple[str, ...] = ()
    opens: tuple[str, ...] = ()
    predecessor: str | None = None
    logic: str | None = None

    def params(self, expected_predecessor: str | None = None) -> dict[str, Any]:
        """The request parameters.

        A world's logic (`logic`, a Lean term of type `GaiMua.Discover.LogicSpec`) is admitted as a witness of that
        type: the kernel elaborates it, so a classical logic is admitted only with a proof of the excluded middle in
        its truth values, and its soundness is `GaiMua.Discover.LogicSpec.sound'` (M4-2, GM-TGD-003).
        """
        wits = [{"carrier": w.carrier, "term": w.term} for w in self.witnesses]
        if self.logic is not None:
            wits.append({"carrier": "GaiMua.Discover.LogicSpec", "term": self.logic})
        p: dict[str, Any] = {
            "declarations": [d.wire() for d in self.decls],
            "witnesses": wits,
            "obligations": [{"name": o.name, "statement": o.statement, "proof": o.proof} for o in self.obligations],
            "reopens": list(self.reopens),
            "opens": list(self.opens),
        }
        if self.predecessor is not None:
            p["predecessor"] = self.predecessor
        if expected_predecessor is not None:
            p["expected_predecessor"] = expected_predecessor
        return p


@dataclass(slots=True)
class Admission:
    """The kernel's answer: admitted or refused with its code, the world digest and the evidence."""

    name: str
    admitted: bool
    world: str
    code: str = ""
    evidence: dict[str, Any] = field(default_factory=dict[str, Any])


@implements("GM-TGD-001", "GM-TGD-003")
def admit(call: Call, spec: WorldSpec, expected_predecessor: str | None = None) -> Admission:
    """Ask the kernel to admit a world."""
    reply = call("world.admit", spec.params(expected_predecessor))
    out = cast(dict[str, Any], reply.get("outcome") or {})
    ev = cast(dict[str, Any], out.get("value") or out.get("evidence") or {})
    return Admission(spec.name, out.get("tag") == "Success", str(ev.get("world", "")), str(out.get("code", "")), ev)


def _head(term: str) -> str | None:
    tok = term.split(maxsplit=1)[0] if term.split() else ""
    return tok if tok.startswith("GaiMua.") else None


def method_worlds(registry: dict[str, Any]) -> tuple[list[WorldSpec], list[str]]:
    """The method-calculus worlds as Lean-carried worlds, and the worlds with no Lean declaration to carry."""
    entries = cast(list[dict[str, Any]], registry.get("entries") or [])
    bindings = cast(list[dict[str, Any]], registry.get("bindings") or [])
    worlds = [str(w["id"]) for w in cast(list[dict[str, Any]], registry.get("worlds") or [])]
    specs: list[WorldSpec] = []
    bare: list[str] = []
    for wid in worlds:
        refs: list[str] = []
        for e in entries:
            h = _head(str(e.get("certificate", ""))) if e.get("world") == wid else None
            if h and h not in refs:
                refs.append(h)
        mine = [b for b in bindings if b.get("world") == wid]
        for b in mine:
            h = _head(str(b.get("instance_term", "")))
            if h and h not in refs:
                refs.append(h)
        if not refs or not mine:
            bare.append(wid)
            continue
        wits = tuple(Witness("_", str(b["instance_term"])) for b in mine)
        specs.append(WorldSpec(wid, tuple(Decl(r, "reference") for r in refs), wits))
    return specs, bare
