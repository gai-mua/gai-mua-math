"""The finite shape of Lefschetz's standard conjecture B, as a world the engine can extend (M3.5-PLAN §6.1, LT-C).

A **Lefschetz world** is the rational cohomology `H = ⊕ Hⁱ` of a smooth projective variety of dimension `d`, given by
a basis graded by degree, the Poincaré pairing, the operator `L` (cup product with the hyperplane class), and a list of
*declared algebraic correspondences*: operators on `H` that are known to be induced by algebraic cycles on `X × X`,
each with the reason it is algebraic. The question of B in degree `i` is whether the inverse `Λ` of
`L^{d−i}: Hⁱ → H^{2d−i}` (extended by zero) is a ℚ-combination of algebraic correspondences.

The engine answers it in rounds. Each round asks ring R1 (`judge span_obstruction`) whether `Λ` lies in the span of
the current correspondences. A certified span obstruction (`span_sound`) enters the ledger, and a registered remedy
proposes new algebraic correspondences; each remedy is a rule that preserves algebraicity:

* **composition** — the composite of two correspondences is a correspondence (`[Z₁] ∘ [Z₂] = [Z₁ ∘ Z₂]`);
* **exterior product** — for algebraic classes `α, β` on `X`, the class `α × β` on `X × X` is algebraic, and acts by
  `x ↦ (∫ x · α) β` (this is how the Künneth components of `Pᵈ` become algebraic);

and nothing else: in particular the matrix transpose is not offered, because the transpose of a correspondence acts
by the adjoint for the Poincaré pairing, not by the matrix transpose of a basis. A round with no new generator ends the
campaign with the last certified obstruction: in this world, with these rules, the declared cycles do not suffice.

Everything here is exact over ℚ (`fractions.Fraction`) and only proposes; the verdicts are the kernel's.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, cast

from gaimua.attack.obstruction import CertifiedObstruction, ObstructionLedger, certify

Matrix = list[list[Fraction]]
Call = Callable[[str, dict[str, Any]], dict[str, Any]]


def zeros(n: int) -> Matrix:
    """The zero matrix of size n."""
    return [[Fraction(0)] * n for _ in range(n)]


def mat_mul(a: Matrix, b: Matrix) -> Matrix:
    """The product of two square matrices over ℚ."""
    n = len(a)
    return [[sum((a[i][k] * b[k][j] for k in range(n)), Fraction(0)) for j in range(n)] for i in range(n)]


def flat(a: Matrix) -> list[list[int]]:
    """A matrix as a vector of ℚ in the kernel's wire form `[num, den]`."""
    return [[x.numerator, x.denominator] for row in a for x in row]


@dataclass(frozen=True, slots=True)
class Correspondence:
    """An operator on `H` known to be induced by an algebraic cycle, with the reason it is algebraic."""

    name: str
    matrix: Matrix
    reason: str


@dataclass(slots=True)
class LefschetzWorld:
    """`H` with a graded basis, the Poincaré pairing, the declared algebraic classes and correspondences."""

    name: str
    dim: int
    degrees: list[int]
    pairing: Matrix
    classes: dict[str, list[Fraction]]
    correspondences: list[Correspondence]

    def exterior(self, a: str, b: str) -> Correspondence:
        """The correspondence of `α × β`: `x ↦ (∫ x · α) β`, where `∫ x · α` is the Poincaré pairing."""
        alpha, beta = self.classes[a], self.classes[b]
        n = len(self.degrees)
        col = [sum((self.pairing[k][j] * alpha[j] for j in range(n)), Fraction(0)) for k in range(n)]
        m = [[beta[i] * col[k] for k in range(n)] for i in range(n)]
        return Correspondence(f"{a}×{b}", m, f"exterior product of the algebraic classes {a} and {b}")


def projective_space(d: int) -> tuple[LefschetzWorld, Matrix]:
    """`Pᵈ`: `H = ℚ[h]/(h^{d+1})`, basis `hᵏ` in degree `2k`, `∫ hᵃ · hᵇ = [a + b = d]`, `L = h`.

    The target is the inverse of `L^{d−2k}: H^{2k} → H^{2d−2k}` for every `k < d/2`, on the whole of `H` (zero
    elsewhere).
    """
    n = d + 1
    pairing = [[Fraction(int(a + b == d)) for b in range(n)] for a in range(n)]
    lop = zeros(n)
    for k in range(d):
        lop[k + 1][k] = Fraction(1)
    target = zeros(n)
    for k in range(n):
        if 2 * k < d:
            target[k][d - k] = Fraction(1)
    classes = {f"h^{a}": [Fraction(int(i == a)) for i in range(n)] for a in range(n)}
    ident = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    world = LefschetzWorld(
        f"P^{d}",
        d,
        [2 * k for k in range(n)],
        pairing,
        classes,
        [
            Correspondence("Δ", ident, "the diagonal"),
            Correspondence("L", lop, "the diagonal cut by a hyperplane, Δ · (h × 1)"),
        ],
    )
    return world, target


@dataclass(slots=True)
class Round:
    """One round: the generators, the verdict of ring R1, and the remedy applied."""

    generators: list[str]
    verdict: str
    obstruction: str = ""
    remedy: str = ""
    added: list[str] = field(default_factory=list[str])


@dataclass(slots=True)
class LefschetzCampaign:
    """The rounds of one world, until the target is in the span or no remedy adds a generator."""

    world: str
    rounds: list[Round] = field(default_factory=list[Round])
    outcome: str = "Unknown"
    coefficients: list[str] = field(default_factory=list[str])


def _compositions(cs: list[Correspondence], seen: set[str]) -> list[Correspondence]:
    out: list[Correspondence] = []
    for a in cs:
        for b in cs:
            m = mat_mul(a.matrix, b.matrix)
            key = str(flat(m))
            if key not in seen:
                seen.add(key)
                out.append(Correspondence(f"{a.name}∘{b.name}", m, f"composite of {a.name} and {b.name}"))
    return out


def _exteriors(world: LefschetzWorld, seen: set[str]) -> list[Correspondence]:
    out: list[Correspondence] = []
    for a in world.classes:
        for b in world.classes:
            c = world.exterior(a, b)
            key = str(flat(c.matrix))
            if key not in seen:
                seen.add(key)
                out.append(c)
    return out


REMEDIES = ("composition", "exterior product")
MAX_ROUNDS = 6


def run(
    world: LefschetzWorld,
    target: Matrix,
    call: Call,
    ledger: ObstructionLedger,
    *,
    allowed: tuple[str, ...] = REMEDIES,
) -> LefschetzCampaign:
    """Rounds of judgment and remedy, the allowed remedies in their order (composition, then exterior products)."""
    camp = LefschetzCampaign(world.name)
    gens = list(world.correspondences)
    seen = {str(flat(c.matrix)) for c in gens}
    every: list[tuple[str, Callable[[], list[Correspondence]]]] = [
        ("composition", lambda: _compositions(gens, seen)),
        ("exterior product", lambda: _exteriors(world, seen)),
    ]
    remedies = [r for r in every if r[0] in allowed]
    stage = 0
    for _ in range(MAX_ROUNDS):
        req = {"judgment": "span_obstruction", "generators": [flat(c.matrix) for c in gens], "target": flat(target)}
        rep = call("judge", req)
        value = cast(dict[str, Any], cast(dict[str, Any], rep.get("outcome") or {}).get("value") or {})
        rnd = Round([c.name for c in gens], str(value.get("class") or rep.get("outcome", {}).get("tag")))
        camp.rounds.append(rnd)
        if rnd.verdict == "in-span":
            camp.outcome = "in-span"
            coeffs = cast(list[list[int]], value["coefficients"])
            camp.coefficients = [
                f"{c.name}: {Fraction(n, d)}" for c, (n, d) in zip(gens, coeffs, strict=True) if n != 0
            ]
            return camp
        ob = certify(req, rep)
        if not isinstance(ob, CertifiedObstruction):
            camp.outcome = "undetermined"
            return camp
        rnd.obstruction = ledger.admit(ob).event_id
        added: list[Correspondence] = []
        while not added and stage < len(remedies):
            rnd.remedy, make = remedies[stage]
            added = make()
            if not added:
                stage += 1
        if not added:
            camp.outcome = "obstructed"
            return camp
        rnd.added = [c.name for c in added]
        gens.extend(added)
    camp.outcome = "rounds exhausted"
    return camp
