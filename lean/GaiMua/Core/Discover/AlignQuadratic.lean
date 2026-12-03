module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Data.Fintype.Fin
public import GaiMua.Core.Attack.Certified
public import GaiMua.Req

/-!
# The quadratic-form world: its shadow aligned with Mathlib (M4-1; M4-PLAN §1.2)

The shadow of the quadratic-form world is a diagonal form with integer weights, a list `f`; the engine computes its
signature by counting signs (`GaiMua.Attack.signs`). The Lean object is Mathlib's weighted sum of squares over ℚ with
the same weights, and its signature is Mathlib's `sigPos` and `sigNeg` (the maximal dimensions of positive- and
negative-definite subspaces, Sylvester's law of inertia).

`signs_align`: the signature the shadow computes is Mathlib's signature of the form. So a judgment about signatures
made on the shadow — in particular the second half of the local-invariant obstruction, "the signatures differ"
(`localInvariant_sound`) — is a statement about the quadratic forms themselves.

The kernel service does not import this module (H6): it lives in the library and is audited with it.
-/

@[expose] public section

namespace GaiMua.Discover

open QuadraticMap Finset

/-- The weights of the shadow as a function on `Fin f.length`, in ℚ. -/
def weights (f : List Int) : Fin f.length → ℚ := fun i => (f.get i : ℚ)

/-- Counting the indices of `Fin n` that satisfy a predicate of `v` is counting the list `ofFn v`. -/
theorem card_filter_ofFn (p : Int → Prop) [DecidablePred p] :
    ∀ (n : Nat) (v : Fin n → Int), #{i : Fin n | p (v i)} = (List.ofFn v).countP (fun x => decide (p x))
  | 0, v => by simp
  | n + 1, v => by
    rw [Fin.card_filter_univ_succ', List.ofFn_succ, List.countP_cons,
      card_filter_ofFn p n (fun i => v i.succ)]
    split_ifs <;> simp_all [add_comm]

theorem ncard_get (f : List Int) (p : Int → Prop) [DecidablePred p] :
    {i : Fin f.length | p (f.get i)}.ncard = f.countP (fun x => decide (p x)) := by
  have h := card_filter_ofFn p f.length f.get
  rw [List.ofFn_get] at h
  rw [← h, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

/-- **The shadow's signature is Mathlib's signature** of the weighted sum of squares with the same weights. -/
@[gaimua_req "GM-TGD-002"]
theorem signs_align (f : List Int) :
    sigPos (weightedSumSquares ℚ (weights f)) = (Attack.signs f).1 ∧
      sigNeg (weightedSumSquares ℚ (weights f)) = (Attack.signs f).2 := by
  rw [QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]
  simp only [weights, Attack.signs, Int.cast_pos, Int.cast_lt_zero]
  constructor
  · rw [ncard_get f (fun x => 0 < x), List.countP_eq_length_filter]
  · rw [ncard_get f (fun x => x < 0), List.countP_eq_length_filter]

/-- **The local-invariant obstruction, about quadratic forms**: an accepted certificate names two forms whose
Mathlib signatures differ, while their local data at the listed primes agree. -/
@[gaimua_req "GM-TGD-002"]
theorem localInvariant_forms (f g : List Int) (primes : List Nat) (h : Attack.checkLocalInvariant f g primes = true) :
    (∀ p ∈ primes, Attack.localAt f p = Attack.localAt g p) ∧
      (sigPos (weightedSumSquares ℚ (weights f)), sigNeg (weightedSumSquares ℚ (weights f))) ≠
        (sigPos (weightedSumSquares ℚ (weights g)), sigNeg (weightedSumSquares ℚ (weights g))) := by
  obtain ⟨-, hp, hs⟩ := Attack.localInvariant_sound f g primes h
  refine ⟨hp, ?_⟩
  rw [(signs_align f).1, (signs_align f).2, (signs_align g).1, (signs_align g).2]
  exact hs

end GaiMua.Discover
