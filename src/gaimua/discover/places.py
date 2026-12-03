"""The site of places of ℚ and its two generation actions: refine the cover, change the topology (L3; M4-2, M4-3).

A space of diagonal forms over ℚ (entries from a set, a rank) is judged on the cover by the listed places. Each round
asks ring R1 whether the local data at those places determine the signature on the whole space
(`judge determines`, `determines_sound`):

* when they do not, the kernel returns a certified pair (`localInvariant_sound`), the gate authorizes `refineCover`,
  and ring R1 says which primes up to a bound separate the pair (`judge refinement_useless`); the smallest is added
  (`refine_separates`), and the round is repeated;
* when no prime up to the bound separates it, that is a certified *refinement-useless* obstruction
  (`refinement_useless_sound`, §31.8 of the specification): the gate authorizes `changeTopology`, and the real place
  is added to the site — its stalk is the signature (`real_place_separates`). The conclusion is then stated with the
  real place, which is its descent obligation.

Every obstruction removed by an action is an Aha event of type `generated`; the run records the places it ended
with, and whether the finite places sufficed.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any, cast

from gaimua.attack.obstruction import CertifiedObstruction, certify
from gaimua.discover.aha import Aha
from gaimua.discover.corr import Books
from gaimua.discover.trigger import Gate
from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]
REAL = "∞"
MAX_ROUNDS = 8


@dataclass(frozen=True, slots=True)
class FormSpace:
    """The diagonal forms of a rank with entries from a set."""

    entries: tuple[int, ...]
    rank: int


@dataclass(slots=True)
class PlacesRun:
    """The rounds of one space: the places, the kernel's verdicts and the actions."""

    space: FormSpace
    places: list[int | str]
    rounds: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    outcome: str = "Unknown"
    aha: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])

    @property
    def finite(self) -> list[int]:
        """The finite places."""
        return [p for p in self.places if isinstance(p, int)]


def _value(rep: dict[str, Any]) -> dict[str, Any]:
    return cast(dict[str, Any], cast(dict[str, Any], rep.get("outcome") or {}).get("value") or {})


@implements("GM-TGD-004", "GM-TGD-006")
def run_places(space: FormSpace, call: Call, books: Books, start: list[int], *, bound: int = 31) -> PlacesRun:
    """Refine and change the topology until the signature is determined on the space."""
    gate = Gate(call)
    run = PlacesRun(space, list(start))
    pending: list[tuple[CertifiedObstruction, str, str]] = []

    def credit(verdict: dict[str, Any], theorem: str) -> None:
        for i, (ob, action, obj) in enumerate(pending):
            a = Aha(
                "generated",
                books.run,
                i,
                ob.digest,
                ob.kind,
                action,
                obj,
                theorem,
                verdict,
                "places",
                attribution="L3",
                claimed=("N1",),
                evidence={"term": obj, "removed_obstruction": ob.digest},
            )
            books.aha.admit(a)
            run.aha.append({"type": a.type, "round": i, "obstruction_kind": ob.kind, "action": action, "object": obj})

    for _ in range(MAX_ROUNDS):
        req = {"judgment": "determines", "entries": list(space.entries), "rank": space.rank, "primes": run.finite}
        rep = call("judge", req)
        v = _value(rep)
        rnd: dict[str, Any] = {"places": list(run.places), "verdict": v.get("class")}
        run.rounds.append(rnd)
        if v.get("class") == "determined":
            run.outcome = "determined by the finite places"
            credit(
                {"tag": "Success", "judgment": "determines", "class": "determined"}, "GaiMua.Discover.determines_sound"
            )
            return run
        ob = certify(req, rep)
        if not isinstance(ob, CertifiedObstruction):
            run.outcome = "undetermined"
            return run
        books.ledger.admit(ob)
        auth = gate.authorize(ob, "refineCover")
        f, g = cast(list[int], v["form"]), cast(list[int], v["other"])
        rnd["pair"] = [f, g]
        ureq = {"judgment": "refinement_useless", "form": f, "other": g, "primes": run.finite, "bound": bound}
        urep = call("judge", ureq)
        u = _value(urep)
        if u.get("class") == "refinable":
            sep = [int(p) for p in cast(list[int], u["separating_primes"])]
            p = sep[0]
            run.places.append(p)
            rnd.update(action=auth.action, theorem=auth.theorem, added=p)
            pending.append((ob, auth.action, f"the prime {p}"))
            continue
        uob = certify(ureq, urep)
        if not isinstance(uob, CertifiedObstruction):
            run.outcome = "undetermined"
            return run
        books.ledger.admit(uob)
        tauth = gate.authorize(uob, "changeTopology")
        run.places.append(REAL)
        rnd.update(refinement="useless", bound=bound, action=tauth.action, theorem=tauth.theorem, added=REAL)
        pending.append((uob, tauth.action, "the real place"))
        run.outcome = f"the finite places up to {bound} do not determine it; determined with the real place"
        credit(
            {"tag": "Success", "judgment": "refinement_useless", "class": u.get("class"), "bound": bound},
            "GaiMua.Discover.real_place_separates",
        )
        return run
    run.outcome = "rounds exhausted"
    return run
