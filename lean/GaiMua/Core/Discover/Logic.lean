module

public import Mathlib.Order.Heyting.Regular
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.Nucleus
public import Mathlib.Order.Fin.Basic
public import GaiMua.Req
public import GaiMua.Core.Discover.Formula

/-!
# Settable internal logics (M4-2; M4-PLAN §1.11, extension TGD)

A world of GMUS may carry its own logic. Lean is the meta-logic that decides everything; an internal logic is an
object-level structure inside Lean with three parts, and it is admitted as a world's logic exactly when all three are
present:

1. **an object**: a syntax (`PForm`, propositional formulas over atoms, with the geometric fragment marked) and a
   truth object `Ω`, a Heyting algebra (for a topos, the frame of `J`-closed sieves of its site);
2. **a semantics**: the value of a formula under a valuation of the atoms (`PForm.eval`, the Kripke–Joyal semantics
   read in `Ω`: a stage forces `φ` exactly when it lies below its value);
3. **a soundness theorem**: whatever the logic derives holds at every stage (`LogicSpec.sound`).

The deductive system is natural deduction (`Derives`), intuitionistic, with the excluded middle as one optional rule.
`sound` proves it in every Heyting algebra in which the rules the logic uses hold, so a `LogicSpec` is a Heyting
algebra together with the evidence for the rules it adds: intuitionistic logic in any Heyting algebra
(`LogicSpec.intuitionistic`), classical logic in a Boolean one (`LogicSpec.classical`). A logic's principles are
conditions on its model, never Lean axioms: the trusted base is unchanged.

**Changing the logic is a generation action, and each change says what comes back.**

* **Transport by logical form** (`geometric_transport`): the inverse image of a geometric morphism preserves finite
  meets, joins, top and bottom, hence the value of every *geometric* formula (`⊤`, `⊥`, `∧`, `∨`, atoms). Implication
  and negation are not preserved in general (`nongeometric_not_transported`: the bounded lattice map of the
  three-element chain onto `Bool` that keeps only the top moves `¬m` but not `m`).
* **The double-negation subtopos** (`toRegular_eval`, `classical_transport`, `regular_transport`): in the Boolean
  algebra of regular elements one may reason classically; double negation is a Heyting map onto it, so a classical
  derivation of `φ` gives `¬¬φ` in the original logic, and gives `φ` exactly when its value is `¬¬`-stable. In the
  three-element chain the excluded middle fails at the middle element while its double negation holds
  (`lem_fails_in_chain`).
* **Another Lawvere–Tierney topology** (`descend_obligation_sound`): a formula true in the subtopos of a nucleus `j`
  has `j`-value `⊤`; it descends to the ambient logic once its value is `j`-closed, which is the descent obligation the
  action must discharge.

Logics whose truth values are not a Heyting algebra (linear, some paraconsistent logics) can be defined and verified
in Lean as well, but they are not internal logics of a topos and the transport theorems here do not apply to them;
they are a different type (`LogicSpec` requires a Heyting algebra).
-/

@[expose] public section

namespace GaiMua.Discover

namespace PForm

/-- The value of a formula in a Heyting algebra, under a valuation of the atoms. -/
def eval {α : Type*} [HeytingAlgebra α] (v : Nat → α) : PForm → α
  | .atom i => v i
  | .top => ⊤
  | .bot => ⊥
  | .conj a b => eval v a ⊓ eval v b
  | .disj a b => eval v a ⊔ eval v b
  | .impl a b => eval v a ⇨ eval v b

end PForm

/-- The value of a context: the meet of its formulas. -/
def ctxEval {α : Type*} [HeytingAlgebra α] (v : Nat → α) (Γ : List PForm) : α :=
  Γ.foldr (fun φ acc => φ.eval v ⊓ acc) ⊤

/-- Natural deduction; `lem` is available only when `c` (classical) holds. -/
inductive Derives (c : Bool) : List PForm → PForm → Prop where
  | hyp {Γ φ} : φ ∈ Γ → Derives c Γ φ
  | topI {Γ} : Derives c Γ .top
  | botE {Γ φ} : Derives c Γ .bot → Derives c Γ φ
  | conjI {Γ a b} : Derives c Γ a → Derives c Γ b → Derives c Γ (.conj a b)
  | conjE₁ {Γ a b} : Derives c Γ (.conj a b) → Derives c Γ a
  | conjE₂ {Γ a b} : Derives c Γ (.conj a b) → Derives c Γ b
  | disjI₁ {Γ a b} : Derives c Γ a → Derives c Γ (.disj a b)
  | disjI₂ {Γ a b} : Derives c Γ b → Derives c Γ (.disj a b)
  | disjE {Γ a b φ} : Derives c Γ (.disj a b) → Derives c (a :: Γ) φ → Derives c (b :: Γ) φ → Derives c Γ φ
  | implI {Γ a b} : Derives c (a :: Γ) b → Derives c Γ (.impl a b)
  | implE {Γ a b} : Derives c Γ (.impl a b) → Derives c Γ a → Derives c Γ b
  | lem {Γ a} : c = true → Derives c Γ (.disj a a.neg)

theorem ctxEval_le_of_mem {α : Type*} [HeytingAlgebra α] (v : Nat → α) :
    ∀ {Γ : List PForm} {φ : PForm}, φ ∈ Γ → ctxEval v Γ ≤ φ.eval v
  | [], _, h => by simp at h
  | ψ :: Γ, φ, h => by
    simp only [ctxEval, List.foldr_cons] at *
    rcases List.mem_cons.mp h with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ctxEval_le_of_mem v h)

/-- **Soundness.** In a Heyting algebra in which the excluded middle holds whenever the logic uses it, a derivable
sequent holds: the value of the context is below the value of the conclusion. -/
@[gaimua_req "GM-TGD-003"]
theorem sound {α : Type*} [HeytingAlgebra α] (v : Nat → α) {c : Bool} (hlem : c = true → ∀ x : α, x ⊔ xᶜ = ⊤) :
    ∀ {Γ : List PForm} {φ : PForm}, Derives c Γ φ → ctxEval v Γ ≤ φ.eval v := by
  intro Γ φ d
  induction d with
  | hyp h => exact ctxEval_le_of_mem v h
  | topI => exact le_top
  | botE _ ih => exact ih.trans bot_le
  | conjI _ _ iha ihb => exact le_inf iha ihb
  | conjE₁ _ ih => exact ih.trans inf_le_left
  | conjE₂ _ ih => exact ih.trans inf_le_right
  | disjI₁ _ ih => exact ih.trans le_sup_left
  | disjI₂ _ ih => exact ih.trans le_sup_right
  | @disjE Γ a b φ _ _ _ ih iha ihb =>
    simp only [ctxEval, List.foldr_cons, PForm.eval] at ih iha ihb ⊢
    calc ctxEval v Γ ≤ (a.eval v ⊔ b.eval v) ⊓ ctxEval v Γ := le_inf ih le_rfl
      _ = a.eval v ⊓ ctxEval v Γ ⊔ b.eval v ⊓ ctxEval v Γ := inf_sup_right _ _ _
      _ ≤ φ.eval v := sup_le iha ihb
  | implI _ ih =>
    simp only [ctxEval, List.foldr_cons, PForm.eval] at ih ⊢
    exact le_himp_iff.mpr (by rw [inf_comm]; exact ih)
  | implE _ _ ihf iha =>
    simp only [PForm.eval] at ihf
    exact le_trans (le_inf ihf iha) (by rw [inf_comm]; exact inf_himp_le)
  | @lem Γ a hc =>
    simp only [PForm.eval, PForm.neg, himp_bot, hlem hc (a.eval v)]
    exact le_top

/-- A logic a world may carry: a Heyting algebra of truth values and the evidence for the rules it adds. -/
structure LogicSpec where
  Ω : Type
  [heyting : HeytingAlgebra Ω]
  classical : Bool
  geometricOnly : Bool
  lem : classical = true → ∀ x : Ω, x ⊔ xᶜ = ⊤

attribute [instance] LogicSpec.heyting

namespace LogicSpec

/-- The formulas the logic speaks about. -/
def admits (L : LogicSpec) (φ : PForm) : Bool := !L.geometricOnly || φ.geometric

/-- **Soundness of a world's logic.** -/
@[gaimua_req "GM-TGD-003"]
theorem sound' (L : LogicSpec) (v : Nat → L.Ω) {Γ : List PForm} {φ : PForm} (d : Derives L.classical Γ φ) :
    ctxEval v Γ ≤ φ.eval v :=
  GaiMua.Discover.sound v L.lem d

/-- Intuitionistic logic in a Heyting algebra. -/
def intuitionistic (Ω : Type) [HeytingAlgebra Ω] : LogicSpec := ⟨Ω, false, false, fun h => by cases h⟩

/-- Classical logic in a Boolean algebra. -/
def classicalIn (Ω : Type) [BooleanAlgebra Ω] : LogicSpec := ⟨Ω, true, false, fun _ _ => sup_compl_eq_top⟩

end LogicSpec

/-! ## Transport by logical form -/

/-- **Geometric formulas are transported** along any map preserving finite meets, joins, top and bottom — in
particular along the inverse image of a geometric morphism. -/
@[gaimua_req "GM-TGD-003"]
theorem geometric_transport {α β : Type*} [HeytingAlgebra α] [HeytingAlgebra β] (f : BoundedLatticeHom α β)
    (v : Nat → α) : ∀ φ : PForm, φ.geometric = true → f (φ.eval v) = φ.eval (f ∘ v)
  | .atom _, _ => rfl
  | .top, _ => map_top f
  | .bot, _ => map_bot f
  | .conj a b, h => by
    simp only [PForm.geometric, Bool.and_eq_true] at h
    simp only [PForm.eval, map_inf, geometric_transport f v a h.1, geometric_transport f v b h.2]
  | .disj a b, h => by
    simp only [PForm.geometric, Bool.and_eq_true] at h
    simp only [PForm.eval, map_sup, geometric_transport f v a h.1, geometric_transport f v b h.2]
  | .impl _ _, h => by simp [PForm.geometric] at h

/-- The map of the three-element chain `0 < 1 < 2` onto `Bool` that keeps only the top. -/
def keepTop : BoundedLatticeHom (Fin 3) Bool where
  toFun x := decide (x = 2)
  map_sup' := by decide
  map_inf' := by decide
  map_top' := by decide
  map_bot' := by decide

/-- **A non-geometric formula is not transported**: `¬m` at the middle element `m`. -/
@[gaimua_req "GM-TGD-003"]
theorem nongeometric_not_transported :
    keepTop ((PForm.atom 0).neg.eval (fun _ => (1 : Fin 3))) ≠ (PForm.atom 0).neg.eval (keepTop ∘ fun _ => (1 : Fin 3)) := by
  decide

/-! ## The double-negation subtopos -/

open Heyting Heyting.Regular in
theorem toRegular_sup {α : Type*} [HeytingAlgebra α] (a b : α) : toRegular (a ⊔ b) = toRegular a ⊔ toRegular b := by
  apply Regular.coe_injective
  simp only [Regular.coe_toRegular, Regular.coe_sup, compl_sup_distrib, compl_compl_compl]

open Heyting Heyting.Regular in
/-- **Double negation is a Heyting map onto the regular elements**: it commutes with the value of every formula. -/
@[gaimua_req "GM-TGD-003"]
theorem toRegular_eval {α : Type*} [HeytingAlgebra α] (v : Nat → α) :
    ∀ φ : PForm, toRegular (φ.eval v) = φ.eval (toRegular ∘ v)
  | .atom _ => rfl
  | .top => Regular.coe_injective (by simp [Regular.coe_toRegular, PForm.eval])
  | .bot => Regular.coe_injective (by simp [Regular.coe_toRegular, PForm.eval])
  | .conj a b => by
    simp only [PForm.eval, ← toRegular_eval v a, ← toRegular_eval v b]
    exact Regular.coe_injective (by simp [Regular.coe_toRegular, Regular.coe_inf, compl_compl_inf_distrib])
  | .disj a b => by simp only [PForm.eval, ← toRegular_eval v a, ← toRegular_eval v b, toRegular_sup]
  | .impl a b => by
    simp only [PForm.eval, ← toRegular_eval v a, ← toRegular_eval v b]
    exact Regular.coe_injective (by simp [Regular.coe_toRegular, Regular.coe_himp, compl_compl_himp_distrib])

open Heyting Heyting.Regular in
/-- **Classical reasoning in the double-negation subtopos comes back as its double negation.** -/
@[gaimua_req "GM-TGD-003"]
theorem classical_transport {α : Type*} [HeytingAlgebra α] (v : Nat → α) {φ : PForm} (d : Derives true [] φ) :
    (φ.eval v)ᶜᶜ = ⊤ := by
  have h := sound (toRegular ∘ v) (fun _ (x : Regular α) => sup_compl_eq_top) d
  simp only [ctxEval, List.foldr_nil, top_le_iff] at h
  have := congrArg Regular.val ((toRegular_eval v φ).trans h)
  rwa [← Regular.coe_toRegular, ← Regular.coe_top]

open Heyting Heyting.Regular in
/-- **Only `¬¬`-stable conclusions come back**: a classical derivation gives `φ` itself when its value is regular. -/
@[gaimua_req "GM-TGD-003"]
theorem regular_transport {α : Type*} [HeytingAlgebra α] (v : Nat → α) {φ : PForm} (d : Derives true [] φ)
    (hreg : IsRegular (φ.eval v)) : φ.eval v = ⊤ := by
  rw [← hreg.eq]; exact classical_transport v d

/-- The excluded middle is derivable classically. -/
theorem lem_derivable : Derives true [] (.disj (.atom 0) (PForm.atom 0).neg) := .lem rfl

/-- **In the three-element chain the excluded middle fails at the middle element**, while its double negation holds:
the conclusion of a classical derivation does not come back unless it is `¬¬`-stable. -/
@[gaimua_req "GM-TGD-003"]
theorem lem_fails_in_chain :
    (PForm.disj (.atom 0) (PForm.atom 0).neg).eval (fun _ => (1 : Fin 3)) ≠ ⊤ ∧
      ((PForm.disj (.atom 0) (PForm.atom 0).neg).eval (fun _ => (1 : Fin 3)))ᶜᶜ = ⊤ := by
  decide

/-! ## Another Lawvere–Tierney topology -/

/-- **The descent obligation of a change of topology.** A formula whose value is `⊤` in the subtopos of a nucleus
`j` holds in the ambient logic once its value is `j`-closed. -/
@[gaimua_req "GM-TGD-003"]
theorem descend_obligation_sound {α : Type*} [HeytingAlgebra α] (j : Nucleus α) (v : Nat → α) (φ : PForm)
    (htop : j (φ.eval v) = ⊤) (hclosed : j (φ.eval v) ≤ φ.eval v) : φ.eval v = ⊤ :=
  top_le_iff.mp (htop ▸ hclosed)

end GaiMua.Discover
