import GaiMua.Research.StandardConjectures.Fujiki
import GaiMua.Research.StandardConjectures.BridgeTransport

/-!
# The arithmetic summit for fourfolds of `K3^[2]` type with a K3 bridge (M5, P3.5; T2-A-05)

Let `X` be a fourfold of `K3^[2]` type over `F̄_p` (Fujiki relation, `H⁴ = Sym² H²`), with an orthogonal basis of `H²`
split into divisor classes (`isT = false`, `e₀ = L`) and transcendental classes (`isT = true`). Suppose a **bridge**
to a K3 surface `S`: a map `θ` from `T(X)` to `T(S)`, given by an algebraic correspondence, with `θᵀ q_S θ = q_X` on
`T(X)` (for `X = M_S(v)` a moduli space of stable sheaves, Mukai's isometry `θ_v`, the Chern character of a
quasi-universal family). Then `hodge_type_of_bridge`: **the Hodge-type form is positive definite on every nonzero
primitive algebraic class of codimension 2 of `X`**, given the positivity of the Hodge-type form on algebraic classes
of `T(S) ⊗ T(S) ⊂ H⁴(S × S)` (Ito–Ito–Koshikawa, J. Algebraic Geom. 34 (2025), Thm 1.2: a literature input, `hIIK`).

The geometric inputs (the Fujiki relation, `H⁴ = Sym² H²`, the absence of Tate classes in `NS ⊗ T`, the bridge being
algebraic and isometric) are hypotheses; nothing here asserts them for a particular `X`.
-/

namespace GaiMua.Research.StandardConjectures.Fujiki

open Finset Matrix

variable {k : ℕ}

/-- The transcendental block of a class, and the transcendental form, as matrices. -/
def blockT (isT : Fin (k + 1) → Bool) (S : Fin (k + 1) → Fin (k + 1) → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  fun a b => if isT a = true ∧ isT b = true then S a b else 0

def formT (isT : Fin (k + 1) → Bool) (d : Fin (k + 1) → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.diagonal fun a => if isT a = true then d a else 0

theorem blockT_formT_apply (isT : Fin (k + 1) → Bool) (d : Fin (k + 1) → ℝ) (S : Fin (k + 1) → Fin (k + 1) → ℝ)
    (a b : Fin (k + 1)) : (blockT isT S * formT isT d) a b = blockT isT S a b * (if isT b = true then d b else 0) := by
  simp only [formT, Matrix.mul_diagonal]

theorem trace_blockT (isT : Fin (k + 1) → Bool) (d : Fin (k + 1) → ℝ) (S : Fin (k + 1) → Fin (k + 1) → ℝ)
    (hS : ∀ a b, S a b = S b a) :
    trace (blockT isT S * formT isT d * (blockT isT S * formT isT d)) =
      ∑ a, ∑ b, (if isT a = true ∧ isT b = true then d a * d b * S a b ^ 2 else 0) := by
  set X := blockT isT S * formT isT d with hXdef
  have hX : ∀ i j, X i j = blockT isT S i j * (if isT j = true then d j else 0) := fun i j => by
    rw [hXdef]; exact blockT_formT_apply isT d S i j
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hX]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [blockT]
  by_cases ha : isT a = true <;> by_cases hb : isT b = true <;> simp [ha, hb, hS b a] <;> ring

/-- **Hodge type in codimension 2 through a K3 bridge.** -/
theorem hodge_type_of_bridge {d : Fin (k + 1) → ℝ} (hd0 : 0 < d 0) (isT : Fin (k + 1) → Bool) (h0T : isT 0 = false)
    (hdNS : ∀ i, i ≠ 0 → isT i = false → d i < 0) (S : Fin (k + 1) → Fin (k + 1) → ℝ) (hS : ∀ a b, S a b = S b a)
    (hmix : ∀ a b, isT a ≠ isT b → S a b = 0)
    {n : Type*} [Fintype n] [DecidableEq n] (θ : Matrix n (Fin (k + 1)) ℝ) (qS : Matrix n n ℝ)
    (hθ : θᵀ * qS * θ = formT isT d) (AlgS : Matrix n n ℝ → Prop)
    (hmap : AlgS (θ * blockT isT S * θᵀ)) (hinj : θ * blockT isT S * θᵀ = 0 → blockT isT S = 0)
    (hIIK : ∀ R', AlgS R' → R' ≠ 0 → 0 < trace (R' * qS * (R' * qS)))
    (hp : prim d S) (h0 : ∃ a b, S a b ≠ 0) : 0 < Q d S := by
  have htr := trace_blockT isT d S hS
  have hbridge := GaiMua.Research.StandardConjectures.Bridge.trace_transport θ (formT isT d) qS hθ (blockT isT S)
  refine fujiki_hodge_full hd0 isT h0T hdNS S hS hmix ?_ ?_ hp h0
  · by_cases hz : blockT isT S = 0
    · rw [← htr, hz]; simp
    · rw [← htr, ← hbridge]
      exact (hIIK _ hmap (fun h' => hz (hinj h'))).le
  · rintro ⟨a, b, ha, hb, hab⟩
    have hz : blockT isT S ≠ 0 := by
      intro h'
      apply hab
      have := congrFun (congrFun h' a) b
      simpa [blockT, ha, hb] using this
    rw [← htr, ← hbridge]
    exact hIIK _ hmap (fun h' => hz (hinj h'))

/-- The class `diag(1, 3)` on `H² = ⟨L⟩ ⊕ T`. -/
def S0 : Fin 2 → Fin 2 → ℝ := fun a b => if a = b then (if a = 0 then 1 else 3) else 0

theorem S0_symm : ∀ a b, S0 a b = S0 b a := by
  intro a b; fin_cases a <;> fin_cases b <;> simp [S0]

/-- **Nonempty instance (G-NONVACUOUS):** `H² = ⟨L⟩ ⊕ T` with `q = diag(1, −1)`, `T` of rank one, a bridge to a
rank-one `T(S)` with form `−1`, and the primitive class `S0 = diag(1, 3)`. -/
theorem bridge_nonvacuous : 0 < Q (k := 1) ![1, -1] S0 := by
  refine hodge_type_of_bridge (d := ![1, -1]) (hd0 := by norm_num) (isT := ![false, true]) (h0T := rfl)
    (hdNS := fun i hi hT => by fin_cases i <;> simp_all) (S := S0) (hS := S0_symm)
    (hmix := fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [S0])
    (θ := Matrix.of fun (_ : Fin 1) (j : Fin 2) => if j = 1 then (1 : ℝ) else 0) (qS := -1)
    (hθ := ?_) (AlgS := fun R' => R'ᵀ = R') (hmap := ?_) (hinj := ?_) (hIIK := ?_) (hp := ?_)
    (h0 := ⟨0, 0, by simp [S0]⟩)
  · ext i j; fin_cases i <;> fin_cases j <;> simp [formT, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j; simp [blockT, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h; ext i j
    have := congrFun (congrFun h 0) 0
    fin_cases i <;> fin_cases j <;> simp_all [blockT, S0, Matrix.mul_apply, Fin.sum_univ_two]
  · intro R' _ hR'
    have h00 : R' 0 0 ≠ 0 := by
      intro h; apply hR'; ext i j; fin_cases i; fin_cases j; simpa using h
    simp [Matrix.trace, Matrix.mul_apply]
    positivity
  · intro c
    rw [prim_value _ S0_symm c]
    fin_cases c <;> simp [Fin.sum_univ_two, S0] <;> norm_num

end GaiMua.Research.StandardConjectures.Fujiki
