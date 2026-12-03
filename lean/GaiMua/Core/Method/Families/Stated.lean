module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import GaiMua.Core.Method.Library

/-!
# The four stated families: their instances and soundness statements (proofs in M3/M4)

Each family is given its instance type, the certificate proposition of every role in the order of its declaration
in `GaiMua.Method.Library`, its conclusion, and the statement of its soundness metatheorem as a proposition. None of
these propositions is proved here, and none is assumed: they are definitions of type `Prop`, so no theorem of the
library depends on them, and the library records `soundTheorem := none` for each family, which keeps every instance
of it from being accepted (`[GM-MCL-001]`).

Each statement is written in the simplest world of its family; a role whose certificate holds automatically in that
world (the local solutions and the gluing principle for functions on a set, the dichotomy and the counting of an
abstract increment, the limit and the transfer of propositional valuations) has the certificate `True` there, and
carries content only in the worlds that instantiate it.

* **Pigeonhole (Siegel's lemma).** `M < N` linear equations in `N` integer unknowns with coefficients of absolute
  value at most `B ≥ 1` have a nonzero integer solution with every coordinate at most `(N B)^(M/(N−M))`.
* **LocalGlobal (gluing on a cover).** Local functions on the members of a cover that agree on the overlaps are the
  restrictions of one global function.
* **Density (increment).** A density in `[0, 1]` that, at every step where the configuration is absent, rises by at
  least `η > 0`, finds the configuration within `⌈1/η⌉` steps.
* **Compactness (propositional logic).** A set of propositional formulas every finite subset of which is
  satisfiable is satisfiable.
-/

@[expose] public section

namespace GaiMua.Method

/-! ## Pigeonhole: Siegel's lemma -/

namespace Pigeonhole

structure Inst where
  M : ℕ
  N : ℕ
  B : ℕ
  A : Fin M → Fin N → ℤ

def certs (i : Inst) : List Prop :=
  [0 < i.N, i.M < i.N, 1 ≤ i.B ∧ ∀ r c, |i.A r c| ≤ i.B]

def concl (i : Inst) : Prop :=
  ∃ x : Fin i.N → ℤ, x ≠ 0 ∧ (∀ r, ∑ c, i.A r c * x c = 0) ∧
    ∀ c, (|x c| : ℝ) ≤ ((i.N : ℝ) * i.B) ^ ((i.M : ℝ) / ((i.N : ℝ) - i.M))

/-- The soundness statement of the family (Siegel's lemma); stated, not proved. -/
def SoundStatement : Prop := ∀ i : Inst, (∀ p ∈ certs i, p) → concl i

theorem certs_length (i : Inst) : (certs i).length = Library.pigeonhole.roles.length := rfl

end Pigeonhole

/-! ## LocalGlobal: gluing on a cover -/

namespace LocalGlobal

structure Inst where
  X : Type
  β : Type
  ι : Type
  U : ι → Set X
  s : ∀ i, U i → β

def certs (i : Inst) : List Prop :=
  [⋃ j, i.U j = Set.univ, True,
    ∀ j k (x : i.X) (hj : x ∈ i.U j) (hk : x ∈ i.U k), i.s j ⟨x, hj⟩ = i.s k ⟨x, hk⟩, True]

def concl (i : Inst) : Prop := ∃ g : i.X → i.β, ∀ j (x : i.U j), g x = i.s j x

/-- The soundness statement of the family in the world of functions on a set; stated, not proved. -/
def SoundStatement : Prop := ∀ i : Inst, (∀ p ∈ certs i, p) → concl i

theorem certs_length (i : Inst) : (certs i).length = Library.localGlobal.roles.length := rfl

end LocalGlobal

/-! ## Density: increment -/

namespace Density

structure Inst where
  density : ℕ → ℝ
  found : ℕ → Prop
  η : ℝ

def certs (i : Inst) : List Prop :=
  [True, True, 0 < i.η ∧ ∀ n, ¬ i.found n → i.density (n + 1) ≥ i.density n + i.η,
    ∀ n, 0 ≤ i.density n ∧ i.density n ≤ 1]

def concl (i : Inst) : Prop := ∃ n : ℕ, (n : ℝ) ≤ ⌈1 / i.η⌉ ∧ i.found n

/-- The soundness statement of the family; stated, not proved. -/
def SoundStatement : Prop := ∀ i : Inst, (∀ p ∈ certs i, p) → concl i

theorem certs_length (i : Inst) : (certs i).length = Library.density.roles.length := rfl

end Density

/-! ## Compactness: propositional logic -/

namespace Compactness

/-- Propositional formulas over a type of atoms. -/
inductive Formula (α : Type) where
  | atom : α → Formula α
  | neg : Formula α → Formula α
  | conj : Formula α → Formula α → Formula α

def Formula.eval {α : Type} (v : α → Bool) : Formula α → Bool
  | .atom a => v a
  | .neg f => !f.eval v
  | .conj f g => f.eval v && g.eval v

structure Inst where
  α : Type
  Γ : Set (Formula α)

def certs (i : Inst) : List Prop :=
  [∀ Δ : Finset (Formula i.α), ↑Δ ⊆ i.Γ → ∃ v : i.α → Bool, ∀ f ∈ Δ, f.eval v = true, True, True]

def concl (i : Inst) : Prop := ∃ v : i.α → Bool, ∀ f ∈ i.Γ, f.eval v = true

/-- The soundness statement of the family (the compactness theorem); stated, not proved. -/
def SoundStatement : Prop := ∀ i : Inst, (∀ p ∈ certs i, p) → concl i

theorem certs_length (i : Inst) : (certs i).length = Library.compactness.roles.length := rfl

end Compactness

end GaiMua.Method
