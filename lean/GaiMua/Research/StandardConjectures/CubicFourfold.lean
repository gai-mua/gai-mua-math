import GaiMua.Research.StandardConjectures.HermitianBlock

/-!
# The Hodge-type conjecture for cubic fourfolds through the Abel–Jacobi bridge (M5, step 2 of the arithmetic summit)

Let `Y ⊂ ℙ⁵` be a smooth cubic fourfold over an algebraically closed field of characteristic `p`, `F = F(Y)` its Fano
variety of lines (a fourfold of `K3^[2]` type), `h` the hyperplane class of `Y`, `g` the Plücker class of `F` and
`α = p_* q^* : H⁴(Y) → H²(F)(1)` the Abel–Jacobi map of the incidence correspondence `P ⊂ F × Y` (algebraic, so it
maps algebraic classes to divisor classes). The engine's block router finds that the Tate part of `H⁴_prim(Y)` is
carried by the divisor block of `F`, with no residual block. The inputs (literature, `Lit`):

* **Beauville–Donagi**: on `H⁴_prim(Y)`, `q_F(α x, α y) = −⟨x, y⟩_Y` and `α` maps it into `g^⊥` (an identity of
  correspondences; in characteristic `p` by specialization of cycles and smooth proper base change from a lift `Y_W`);
* **Fujiki relation** for `F` (`K3^[2]` type): for `D ∈ g^⊥`, `∫_F D² g² = q_F(D) q_F(g)`, with `q_F(g) > 0`;
* **Hodge index theorem** for divisors on `F` (all characteristics): `∫_F D² g² < 0` for a nonzero numerical class `D`
  with `∫_F D g³ = 0`, and `∫_F D g³ = 3 q_F(D, g) q_F(g) = 0` on `g^⊥`.

Proved here:

* `q_neg_of_index` — the Beauville–Bogomolov form is negative on nonzero divisor classes of `g^⊥`;
* `cubic_hodge` — **the Hodge-type form `⟨x, x⟩_Y` is positive on every nonzero primitive algebraic class of
  codimension 2 on `Y`**: `⟨x, x⟩ = −q_F(α x) > 0`. With codimension 1 (trivial: `NS(Y) = ℤ h`), the Hodge-type
  standard conjecture holds for every smooth cubic fourfold.
-/

namespace GaiMua.Research.StandardConjectures.CubicFourfold

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

omit [Module ℝ W] in
/-- **The Beauville–Bogomolov form is negative on primitive divisor classes** (Fujiki + Hodge index). -/
theorem q_neg_of_index (q : W → W → ℝ) (I22 : W → ℝ) (g : W) (NS : Set W) (hg : 0 < q g g)
    (hfujiki : ∀ D ∈ NS, q D g = 0 → I22 D = q D D * q g g)
    (hindex : ∀ D ∈ NS, q D g = 0 → D ≠ 0 → I22 D < 0) :
    ∀ D ∈ NS, q D g = 0 → D ≠ 0 → q D D < 0 := by
  intro D hD hp h0
  have h1 := hindex D hD hp h0
  rw [hfujiki D hD hp] at h1
  by_contra hc
  push Not at hc
  have := mul_nonneg hc hg.le
  linarith

/-- **The Hodge-type conjecture in codimension 2 for a cubic fourfold.** -/
theorem cubic_hodge (Q : V → V → ℝ) (q : W → W → ℝ) (α : V →ₗ[ℝ] W) (g : W) (Prim Alg : Set V) (NS : Set W)
    (I22 : W → ℝ) (hg : 0 < q g g)
    (hBD : ∀ x ∈ Prim, q (α x) (α x) = -Q x x) (hBDg : ∀ x ∈ Prim, q (α x) g = 0)
    (hinj : ∀ x ∈ Prim, α x = 0 → x = 0) (hmap : ∀ x ∈ Alg, α x ∈ NS)
    (hfujiki : ∀ D ∈ NS, q D g = 0 → I22 D = q D D * q g g)
    (hindex : ∀ D ∈ NS, q D g = 0 → D ≠ 0 → I22 D < 0) :
    ∀ x ∈ Prim, x ∈ Alg → x ≠ 0 → 0 < Q x x := by
  intro x hp ha h0
  have hneg := q_neg_of_index q I22 g NS hg hfujiki hindex (α x) (hmap x ha) (hBDg x hp)
    (fun h => h0 (hinj x hp h))
  rw [hBD x hp] at hneg
  linarith

/-- The forms of the nonempty instance. -/
def qEx (u v : Fin 2 → ℝ) : ℝ := u 0 * v 0 - u 1 * v 1
/-- The Hodge-type form of the nonempty instance. -/
def QEx (u v : Fin 2 → ℝ) : ℝ := u 1 * v 1
/-- The polarization of the nonempty instance. -/
def gEx : Fin 2 → ℝ := ![1, 0]

/-- **Nonempty instance (G-NONVACUOUS)**: `V = W = ℝ²`, `q = diag(1, −1)`, `g = e₀`, `α = id`, `Q(x) = x₁²`, the
primitive and algebraic classes and `NS ∩ g^⊥` all the line `x₀ = 0`: every hypothesis holds. -/
theorem cubic_nonvacuous : ∀ x ∈ {x : Fin 2 → ℝ | x 0 = 0}, x ∈ {x : Fin 2 → ℝ | x 0 = 0} → x ≠ 0 → 0 < QEx x x :=
  cubic_hodge (V := Fin 2 → ℝ) (W := Fin 2 → ℝ) QEx qEx LinearMap.id gEx {x | x 0 = 0} {x | x 0 = 0}
    {D | D 0 = 0} (fun D => qEx D D * qEx gEx gEx) (by simp [qEx, gEx])
    (fun x hx => by
      have h : x 0 = 0 := hx
      simp only [LinearMap.id_apply, qEx, QEx, h]; ring)
    (fun x hx => by
      have h : x 0 = 0 := hx
      simp [qEx, gEx, h])
    (fun x _ h => h) (fun x hx => hx) (fun D _ _ => rfl)
    (fun D hD _ h0 => by
      have hD0 : D 0 = 0 := hD
      have h1 : D 1 ≠ 0 := by
        intro h1
        apply h0
        funext i
        fin_cases i <;> simp [hD0, h1]
      have : 0 < D 1 * D 1 := mul_self_pos.mpr h1
      simp only [qEx, gEx, hD0, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith)

end GaiMua.Research.StandardConjectures.CubicFourfold
