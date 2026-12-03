import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic

/-!
# Transport of the transcendental trace form along a bridge of worlds (M5-K, K5; arithmetic summit, P3.5)

`Fujiki.fujiki_hodge_full` reduces the Hodge-type conjecture in codimension 2 for a fourfold `X` of `K3^[2]` type to
the positivity of `R ↦ tr((R q_X)²)` on the transcendental block `R` of algebraic classes. A bridge from `X` to a
second world `Y` is a linear map `θ : T(X) → T(Y)` given by an algebraic correspondence with `θᵀ q_Y θ = q_X` (an
isometry of the transcendental forms). For a moduli space `X = M_S(v)` of sheaves on a K3 surface `S`, Mukai's
isometry `θ_v` (the Chern character of a quasi-universal family) is such a bridge to `Y = S`, and `R ↦ θ R θᵀ` sends
the block of an algebraic class of `X` to an algebraic class of `T(S) ⊗ T(S) ⊂ H⁴(S × S)`, whose Hodge-type form on
`S × S` is `tr((θRθᵀ q_S)²)` (it is primitive: `h · T(S) = 0`).

* `trace_transport` — **`tr((θRθᵀ q_Y)²) = tr((R q_X)²)`** when `θᵀ q_Y θ = q_X`;
* `positivity_transport` — positivity on the image therefore gives positivity on `X`, provided `θ` is injective on
  the blocks (`θRθᵀ = 0 → R = 0`).
-/

namespace GaiMua.Research.StandardConjectures.Bridge

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The trace form is carried along an isometry.** -/
theorem trace_transport (θ : Matrix n m ℝ) (qX : Matrix m m ℝ) (qY : Matrix n n ℝ) (h : θᵀ * qY * θ = qX)
    (R : Matrix m m ℝ) : trace (θ * R * θᵀ * qY * (θ * R * θᵀ * qY)) = trace (R * qX * (R * qX)) := by
  have e : θ * R * θᵀ * qY * (θ * R * θᵀ * qY) = θ * (R * (θᵀ * qY * θ) * R * θᵀ * qY) := by
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, h]
  rw [← h]
  simp only [Matrix.mul_assoc]

/-- **Positivity on the far side of the bridge gives positivity on `X`.** -/
theorem positivity_transport (θ : Matrix n m ℝ) (qX : Matrix m m ℝ) (qY : Matrix n n ℝ) (h : θᵀ * qY * θ = qX)
    (Alg : Matrix m m ℝ → Prop) (AlgY : Matrix n n ℝ → Prop) (hmap : ∀ R, Alg R → AlgY (θ * R * θᵀ))
    (hinj : ∀ R : Matrix m m ℝ, θ * R * θᵀ = 0 → R = 0)
    (hY : ∀ R', AlgY R' → R' ≠ 0 → 0 < trace (R' * qY * (R' * qY))) :
    ∀ R, Alg R → R ≠ 0 → 0 < trace (R * qX * (R * qX)) := by
  intro R hR h0
  rw [← trace_transport θ qX qY h R]
  exact hY _ (hmap R hR) (fun h' => h0 (hinj R h'))

end GaiMua.Research.StandardConjectures.Bridge
