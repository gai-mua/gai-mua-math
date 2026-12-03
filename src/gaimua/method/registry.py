"""The skeleton library and the role-substitute registry, as the kernel exports them (`method.library`).

The file `registry.json` beside this module is generated from the Lean sources by `tools/method_registry.py`; the
gate "method registry: no drift" regenerates it and refuses a hand edit. The types here are read-only views; the
orchestrator uses them to schedule work (which skeletons, which worlds, how many combinations), never to decide.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from importlib import resources
from pathlib import Path
from typing import Any

from gaimua.trace import implements


@dataclass(frozen=True, slots=True)
class Role:
    """A role of a skeleton: its interface, the requirement of its certificate, the admitted certificate kinds."""

    name: str
    interface: str
    requirement: str
    kinds: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class Skeleton:
    """A declared skeleton; `sound_theorem` is the Lean name of its soundness metatheorem, `None` while stated."""

    id: str
    family: str
    roles: tuple[Role, ...]
    conclusion: str
    sound_theorem: str | None

    @property
    def proved(self) -> bool:
        """Whether the soundness metatheorem is proved (only then is an instance accepted)."""
        return self.sound_theorem is not None


@dataclass(frozen=True, slots=True)
class World:
    """A world of the registry; a toy world is a finite field, a function field or a finite model."""

    id: str
    toy: bool
    description: str


@dataclass(frozen=True, slots=True)
class Binding:
    """The Lean terms of a skeleton and of its instance in one world."""

    world: str
    skeleton: str
    skeleton_term: str
    instance_term: str


@dataclass(frozen=True, slots=True)
class Entry:
    """A registered stand-in for one role of one skeleton in one world, with its certificate (a Lean term)."""

    world: str
    skeleton: str
    role: str
    stand_in: str
    kind: str
    certificate: str
    profile: tuple[str, ...]
    source: str


@dataclass(frozen=True, slots=True)
class Registry:
    """The exported library, worlds, bindings and entries; `raw` is the export as the kernel gave it."""

    skeletons: tuple[Skeleton, ...]
    worlds: tuple[World, ...]
    bindings: tuple[Binding, ...]
    entries: tuple[Entry, ...]
    raw: dict[str, Any]

    def skeleton(self, sid: str) -> Skeleton:
        """The skeleton with identifier `sid`."""
        for s in self.skeletons:
            if s.id == sid:
                return s
        raise KeyError(sid)

    def world(self, wid: str) -> World:
        """The world with identifier `wid`."""
        for w in self.worlds:
            if w.id == wid:
                return w
        raise KeyError(wid)

    def bound(self, world: str) -> list[Binding]:
        """The bindings of a world."""
        return [b for b in self.bindings if b.world == world]

    def candidates(self, world: str, skeleton: str, role: str) -> list[Entry]:
        """The registered stand-ins of one role of one skeleton in one world."""
        return [e for e in self.entries if (e.world, e.skeleton, e.role) == (world, skeleton, role)]

    def combinations(self, world: str, skeleton: str) -> int:
        """The number of assemblies substitute search would try in `world` (0 when a role has no stand-in)."""
        n = 1
        for r in self.skeleton(skeleton).roles:
            n *= len(self.candidates(world, skeleton, r.name))
        return n


def _registry(doc: dict[str, Any]) -> Registry:
    sks = tuple(
        Skeleton(
            s["id"],
            s["family"],
            tuple(Role(r["name"], r["interface"], r["requirement"], tuple(r["kinds"])) for r in s["roles"]),
            s["conclusion"],
            s["sound_theorem"],
        )
        for s in doc["library"]
    )
    worlds = tuple(World(w["id"], w["toy"], w["description"]) for w in doc["worlds"])
    binds = tuple(Binding(b["world"], b["skeleton"], b["skeleton_term"], b["instance_term"]) for b in doc["bindings"])
    entries = tuple(
        Entry(
            e["world"],
            e["skeleton"],
            e["role"],
            e["stand_in"],
            e["kind"],
            e["certificate"],
            tuple(e["profile"]),
            e["source"],
        )
        for e in doc["entries"]
    )
    return Registry(sks, worlds, binds, entries, doc)


@implements("GM-MCL-004")
def load(path: Path | None = None) -> Registry:
    """The registry exported from the Lean sources (the packaged `registry.json`, or `path`)."""
    if path is not None:
        text = path.read_text(encoding="utf-8")
    else:
        text = resources.files(__package__).joinpath("registry.json").read_text(encoding="utf-8")
    return _registry(json.loads(text))
