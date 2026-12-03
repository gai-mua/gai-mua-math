"""The budget of a portfolio of routes (E7, ring R3): every live route keeps a floor; the rest follows the gaps.

An open problem keeps at least two competing routes (a skeleton in a world). The orchestrator proposes the shares:
each live route receives the floor, and the remainder is divided in proportion to the number of its gaps times their
constructibility (a missing ingredient of the proof is constructible within the paradigm, weight 1; a missing object
of the paradigm needs a world extension, weight 1/2 by default). Ring R1 decides whether the proposal is admissible
(`judge method_portfolio`): two skeletons in play, every live route at or above the floor, the shares within the
whole budget, every gap typed. A route judged unfillable — with no-go evidence — keeps no share.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Final

from gaimua.trace import implements

OBJECT: Final = "missing_paradigm_object"
INGREDIENT: Final = "missing_proof_ingredient"
DEFAULT_CONSTRUCTIBILITY: Final = {INGREDIENT: Fraction(1), OBJECT: Fraction(1, 2)}


@dataclass(frozen=True, slots=True)
class Gap:
    """A role gap of a route and what is missing."""

    role: str
    kind: str


@dataclass(slots=True)
class Route:
    """A route of the portfolio; `no_go` is the reference of the no-go evidence, if the route is unfillable."""

    skeleton: str
    world: str
    gaps: list[Gap] = field(default_factory=list[Gap])
    no_go: dict[str, str] | None = None
    share: Fraction = Fraction(0)

    @property
    def live(self) -> bool:
        """A route without no-go evidence stays in play."""
        return self.no_go is None


def _weight(r: Route, constructibility: dict[str, Fraction]) -> Fraction:
    return sum((constructibility[g.kind] for g in r.gaps), Fraction(0)) or Fraction(1)


@implements("GM-MCL-017")
def allocate(
    routes: Sequence[Route], floor: Fraction, constructibility: dict[str, Fraction] | None = None
) -> list[Route]:
    """Propose shares: the floor for every live route, the remainder by gaps times constructibility."""
    c = constructibility or DEFAULT_CONSTRUCTIBILITY
    live = [r for r in routes if r.live]
    rest = Fraction(1) - floor * len(live)
    if rest < 0:
        raise ValueError(f"a floor of {floor} cannot be given to {len(live)} live routes")
    total = sum((_weight(r, c) for r in live), Fraction(0))
    for r in routes:
        r.share = floor + rest * _weight(r, c) / total if r.live and total else Fraction(0)
    return list(routes)


def _q(x: Fraction) -> Any:
    return x.numerator if x.denominator == 1 else [x.numerator, x.denominator]


def to_wire(problem: str, routes: Sequence[Route], floor: Fraction) -> dict[str, Any]:
    """The portfolio as the kernel reads it."""
    return {
        "problem": problem,
        "floor": _q(floor),
        "routes": [
            {
                "skeleton": r.skeleton,
                "world": r.world,
                "gaps": [{"role": g.role, "kind": g.kind} for g in r.gaps],
                "no_go": r.no_go,
                "share": _q(r.share),
            }
            for r in routes
        ],
    }
