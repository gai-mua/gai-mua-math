"""Generation is triggered only by certified obstructions (M4-3; GM-TGD-006, `GaiMua.Discover.ObsKind`).

A `CertifiedObstruction` (built only from an accepted kernel reply, `gaimua.attack.obstruction.certify`) is one of
the twelve kinds of `GaiMua.Discover.ObsKind`. Its kind determines the generation space — the actions the engine may
take next — and ring R1 states it (`judge obstruction_space`): the actions, the theorem of each, the certifier and the
layer of the kind. `Gate.authorize` is the only way an action is started: it refuses a diagnostic, or anything else
that is not a certified obstruction (`F-TGD-GENERATION-UNCERTIFIED`), and an action outside the space of the
obstruction's kind (`F-TGD-ACTION-OUTSIDE-SPACE`).
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from typing import Any, cast

from gaimua.attack.obstruction import CertifiedObstruction
from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]

# the kinds of the local attack, as kinds of `GaiMua.Discover.ObsKind`
KIND_OF = {
    "span": "span",
    "local-invariant": "not-separated",
    "refutation": "refutation",
    "language-gap": "language-gap",
    "forcing-failure": "forcing-failure",
    "refinement-useless": "refinement-useless",
    "role-gap": "role-gap",
    "cech-class": "cech-class",
    "holonomy": "holonomy",
}


class GenerationRefusal(ValueError):
    """An attempt to start a generation action that the gate refuses."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code


@dataclass(frozen=True, slots=True)
class Space:
    """The generation space of one kind, as ring R1 states it."""

    kind: str
    certifier: str
    layer: str
    actions: dict[str, str]


@dataclass(frozen=True, slots=True)
class Authorization:
    """An action started by the gate: the obstruction that triggered it, its kind, and the theorem of the action."""

    action: str
    kind: str
    obstruction: str
    theorem: str


@implements("GM-TGD-006")
class Gate:
    """The only door to generation: a certified obstruction and an action of its kind's space."""

    def __init__(self, call: Call) -> None:
        self.call = call
        self._spaces: dict[str, Space] = {}

    def space(self, kind: str) -> Space:
        """The generation space of a kind (`judge obstruction_space`), cached per kind."""
        if kind not in self._spaces:
            rep = self.call("judge", {"judgment": "obstruction_space", "kind": kind})
            out = cast(dict[str, Any], rep.get("outcome") or {})
            if out.get("tag") != "Success":
                raise GenerationRefusal(
                    "F-TGD-GENERATION-UNCERTIFIED", f"{kind!r} is not a kind of certified obstruction"
                )
            v = cast(dict[str, Any], out["value"])
            acts = {str(a["action"]).removeprefix("GaiMua.Discover.Action."): str(a["theorem"]) for a in v["space"]}
            self._spaces[kind] = Space(kind, str(v["certifier"]), str(v["layer"]), acts)
        return self._spaces[kind]

    def authorize(self, trigger: object, action: str) -> Authorization:
        """Start `action` on `trigger`, or refuse."""
        if not isinstance(trigger, CertifiedObstruction):
            raise GenerationRefusal(
                "F-TGD-GENERATION-UNCERTIFIED", f"{type(trigger).__name__} is not a certified obstruction"
            )
        kind = KIND_OF[trigger.kind]
        sp = self.space(kind)
        if action not in sp.actions:
            raise GenerationRefusal(
                "F-TGD-ACTION-OUTSIDE-SPACE",
                f"{action} is not in the generation space of {kind} ({sorted(sp.actions)})",
            )
        return Authorization(action, kind, trigger.digest, sp.actions[action])
