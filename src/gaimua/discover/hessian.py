"""P3.2 — Hessian structure laws for the divisor-generated part (T3-ATTACK-PLAN §4 P3.2), falsification first.

Worlds created from data: the Poincaré-duality algebra `A_F` of a random integral quartic `F` in `r` variables (a
fourfold whose `H²` is spanned by divisors), `L = e₀`. The engine computes exactly

* `HR1(F)`: `−∫ a b L²` on primitive degree-2 classes (the Hessian of `F` at `L`, Hodge index);
* `HR2(F)`: `∫ a b` on primitive products of two divisors;
* `HR1(∂_L F)`: the same for the cubic `∂_L F` (the hyperplane section `Y = L`); its form is `−∫_F a b L L`
  with the same primitivity, so it coincides with `HR1(F)` (the engine records this collapse);
* `mixedHR1`: every mixed Hessian `(a, b) ↦ F(a, b, v₁, v₂)` for `v₁, v₂` in a fixed set of directions near `L` has
  the Lorentzian signature `(1, r − 1)` (the degree-1 shadow of the Kähler package);

and tests preregistered candidate laws relating them, reporting every counterexample. A law that survives is a conjecture for the kernel; one that fails is pruned with
its counterexample (G-NOGO).
"""

from __future__ import annotations

import random
from dataclasses import asdict, dataclass
from fractions import Fraction as F
from itertools import combinations_with_replacement
from typing import Any

from gaimua.discover.hodge_mine import hr_inertia


@dataclass(slots=True)
class HWorld:
    seed: int
    r: int
    hr1: bool
    hr2: bool | None
    hr1_section: bool | None
    inertia2: tuple[int, int, int] | None
    mixed_hr1: bool = False


def definite(ine: tuple[int, int, int] | None) -> bool | None:
    if ine is None:
        return None
    return ine[1] == 0 and ine[2] == 0 and ine[0] > 0


def random_quartic(rng: random.Random, r: int) -> dict[tuple[int, ...], F]:
    co = {idx: F(rng.randint(-3, 3)) for idx in combinations_with_replacement(range(r), 4)}
    co[(0, 0, 0, 0)] = F(rng.randint(1, 4))
    return co


def world(seed: int, r: int) -> HWorld:
    rng = random.Random(seed)
    co = random_quartic(rng, r)

    def f(idx: tuple[int, ...]) -> F:
        return co.get(tuple(sorted(idx)), F(0))

    def g(idx: tuple[int, ...]) -> F:  # the cubic ∂_L F (up to the factor 4)
        return co.get(tuple(sorted(idx + (0,))), F(0))

    hr1 = definite(hr_inertia(f, r, 4, 1)) or False
    i2 = hr_inertia(f, r, 4, 2)
    return HWorld(seed, r, hr1, definite(i2), definite(hr_inertia(g, r, 3, 1)), i2, mixed(f, r))


def mixed(f: Any, r: int) -> bool:
    """Every mixed Hessian at pairs of directions `e₀`, `e₀ ± e_k / 5` has signature `(1, r − 1)` (exact)."""
    from gaimua.discover.hodge_mine import inertia  # noqa: PLC0415

    dirs = [[F(int(i == 0)) for i in range(r)]]
    for k in range(1, r):
        for t in (F(1, 5), F(-1, 5)):
            dirs.append([F(int(i == 0)) + (t if i == k else 0) for i in range(r)])
    for v1 in dirs:
        for v2 in dirs:
            m = [
                [sum((f((i, j, k, l)) * v1[k] * v2[l] for k in range(r) for l in range(r)), F(0)) for j in range(r)]
                for i in range(r)
            ]
            if inertia(m) != (1, r - 1, 0):
                return False
    return True


LAWS = {
    "S0: HR1(∂_L F) ⇔ HR1(F) (the hyperplane-section law collapses)": lambda w: w.hr1_section == w.hr1,
    "H1: HR1(F) ⇒ HR2(F)": lambda w: bool(w.hr2),
    "H2: HR1(F) ∧ mixedHR1(F) ⇒ HR2(F)": lambda w: (not w.mixed_hr1) or bool(w.hr2),
    "H3: HR1(F) ∧ HR2(F) ⇒ mixedHR1(F)": lambda w: (not w.hr2) or w.mixed_hr1,
}


def run(n: int, seed0: int = 3200) -> dict[str, Any]:
    ws = [world(seed0 + k, 3 + k % 2) for k in range(n)]
    hi = [w for w in ws if w.hr1 and w.hr2 is not None and w.hr1_section is not None]
    out: dict[str, Any] = {
        "worlds": len(ws),
        "with_HR1": len(hi),
        "HR2_true": sum(1 for w in hi if w.hr2),
        "mixed_true": sum(1 for w in hi if w.mixed_hr1),
        "laws": {},
    }
    for name, law in LAWS.items():
        bad = [w for w in hi if not law(w)]
        out["laws"][name] = {
            "holds_on": len(hi) - len(bad),
            "counterexamples": len(bad),
            "first_counterexample": asdict(bad[0]) if bad else None,
            "survives": not bad,
        }
    out["table"] = {
        f"HR2={a},mixedHR1={b}": sum(1 for w in hi if w.hr2 == a and w.mixed_hr1 == b)
        for a in (True, False)
        for b in (True, False)
    }
    return out
