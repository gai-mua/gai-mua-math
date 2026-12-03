module

public import GaiMua.Core.Method.Optimize

/-!
# Cost models in the exponent ledger (A3)

Three ledgers, decided by `assess` on certificates whose values are computed by the kernel.

**The chain of lifts, simplified model (status `S`).** A synthesis written for this ledger from items 8 and 14 of
Alpöge's note (`RH/analysis/cost-model.md`), not extracted from the formal proof: a faithful extraction was not found
within the reading budget, and the declarations named `BoundAtTwoThree…` in the original concern the places `ℓ = 2`
and `ℓ = 3`, not the exponent `2/3`. The bound exponent `E` of a sum of length `X` and the exponent `θ` of the chain
length `m = X^θ` satisfy: the multiplicity not won by the chain leaves `E ≥ 1 − θ`; the cost of the lifts, counted
naively, gives `E ≥ (1 + θ)/2`. The model is chosen to reproduce the two numbers the note states, and it carries no
evidence about the argument itself.
* `chainNaive_barrier`: with the naive cost the optimum is `E = 2/3` (at `θ = 1/3`); the target `1/2` is behind a
  barrier of size `1/6`, located at both steps, and the remedy registered for the cost step is averaging over a family
  of Hecke characters (E6) — the note's "one would stop at 2/3 a priori".
* `chainAveraged_reached`: with the cost after averaging, `E ≥ θ`, the target `1/2` is reached at `θ = 1/2`: a chain
  of length `√X` — the note's "time to take m like √X".

**Dirichlet's hyperbola method (a general instance).** The divisor sum `Σ_{n ≤ x} d(n)` split at `y = x^θ` has an error
`O(y + x/y)`: `E ≥ θ`, `E ≥ 1 − θ`; the optimum `θ = 1/2` gives Dirichlet's error `O(√x)` (`hyperbola_reached`).
-/

@[expose] public section

namespace GaiMua.Method.CostModels

def theta : Param := ⟨"θ", "exponent", "the chain length m = X^θ"⟩
def expo : Param := ⟨"E", "exponent", "the exponent of the bound"⟩

def domain : List Row :=
  [⟨"θ ≥ 0", [-1, 0], 0, "none"⟩, ⟨"θ ≤ 1", [1, 0], 1, "none"⟩]

/-- The multiplicity the chain does not win: `E ≥ 1 − θ`. -/
def deficit : Row := ⟨"multiplicity not won by the chain", [-1, -1], -1, "lengthen the chain of lifts"⟩

/-- The naive cost of the lifts: `E ≥ (1 + θ)/2`. -/
def naiveCost : Row :=
  ⟨"cost of the lifts, counted naively", [1/2, -1], -1/2, "average over a family of Hecke characters (E6)"⟩

/-- The cost after averaging over a family of Hecke characters: `E ≥ θ`. -/
def averagedCost : Row := ⟨"cost of the lifts, after averaging over Hecke characters", [1, -1], 0, "none"⟩

def chainNaive : Ledger := ⟨[theta, expo], [deficit, naiveCost] ++ domain, [0, 1], 1/2⟩
def chainAveraged : Ledger := ⟨[theta, expo], [deficit, averagedCost] ++ domain, [0, 1], 1/2⟩

/-- **The 2/3 stop is a barrier at a located step.** -/
@[gaimua_req "GM-MCL-012"]
theorem chainNaive_barrier :
    assess chainNaive [1/3, 2/3] [1/3, 2/3, 0, 0] =
      .ok (.barrier (2/3) (1/6) ["multiplicity not won by the chain", "cost of the lifts, counted naively"]
        ["lengthen the chain of lifts", "average over a family of Hecke characters (E6)"]) := by
  decide +kernel

/-- No choice of the chain length reaches the target with the naive cost. -/
@[gaimua_req "GM-MCL-012"]
theorem chainNaive_unreachable :
    ∀ x, feasible chainNaive.A chainNaive.b chainNaive.objective x = true →
      chainNaive.target < LinAlg.dot chainNaive.objective x :=
  assess_barrier_sound chainNaive _ _ _ _ _ _ chainNaive_barrier

/-- **After averaging, the target is reached at θ = 1/2: a chain of length √X.** -/
@[gaimua_req "GM-MCL-010" "GM-MCL-011"]
theorem chainAveraged_reached : assess chainAveraged [1/2, 1/2] [1/2, 1/2, 0, 0] = .ok (.reached [1/2, 1/2] (1/2)) := by
  decide +kernel

theorem chainAveraged_optimal :
    ∀ x', feasible chainAveraged.A chainAveraged.b chainAveraged.objective x' = true →
      LinAlg.dot chainAveraged.objective [1/2, 1/2] ≤ LinAlg.dot chainAveraged.objective x' :=
  (assess_reached_sound chainAveraged _ _ _ _ chainAveraged_reached).2.2.2

/-! ## Dirichlet's hyperbola method -/

def split : Param := ⟨"θ", "exponent", "the split point y = x^θ of the divisor sum"⟩

def hyperbola : Ledger := ⟨[split, expo], [
  ⟨"the range a ≤ y contributes O(y)", [1, -1], 0, "none"⟩,
  ⟨"the complementary range contributes O(x/y)", [-1, -1], -1, "none"⟩] ++ domain, [0, 1], 1/2⟩

/-- **Dirichlet's balance**: the split at `y = √x` gives the error exponent `1/2`, and no split does better. -/
@[gaimua_req "GM-MCL-010"]
theorem hyperbola_reached : assess hyperbola [1/2, 1/2] [1/2, 1/2, 0, 0] = .ok (.reached [1/2, 1/2] (1/2)) := by
  decide +kernel

/-- A forged certificate is refused: these multipliers are not a dual certificate of the ledger. -/
theorem forged_refused : (assess chainNaive [1/2, 1/2] [1/2, 1/2, 0, 0]).toBool = false := by decide +kernel

end GaiMua.Method.CostModels
