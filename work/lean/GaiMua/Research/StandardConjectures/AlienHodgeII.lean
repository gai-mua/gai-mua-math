import GaiMua.Research.StandardConjectures.AlienHodge
import GaiMua.Core.Base.ModFour

/-!
# Alien Hodge Motives II: the general wall theorem, and the AHM conjecture at the summits (plan v20.1, D85)

`AlienHodge` proves the wall equivalence from a hypothesis on the finite product `∏_{ℓ ≠ p} κ_ℓ`. Here that product is
computed. The invariants `κ_ℓ = ε_ℓ(V_B) ε_ℓ(N) (d_A, d_N)_ℓ` are Hasse invariants of **global** rational forms: the
Betti form of the lift and the rational model `N` of the transcendental block. By the product formula
(`ModFour.hasse_formula`), `∏_{ℓ ≠ p} κ_ℓ = κ_∞ κ_p`. So the input of the wall theorem is **purely local at `p` and at
`∞`**:

* `kappa_formula` — `∏_{ℓ ∈ S} κ_ℓ = κ_∞`, where `κ_∞ = (−1)^{C(s₋(V_B), 2)} (−1)^{C(s₋(N), 2)} (d_A, d_N)_∞` is read
  off the signatures;
* `hr_iff_ahc_local` — **the general wall theorem.** Take a fourfold over `F_q` with a lift; a Tate part `L ⊕ V⁺` with
  discriminant `d_A > 0`; a positive algebraic class on the line `L`; and a transcendental block `W` with rational model
  `N` of sign `s_N`. Then an algebraic class of `V⁺` is positive if and only if the Alien Hodge condition holds for `W`,
  provided the **alien parity at `p`** holds: `ε_p · κ_∞ · κ_p · s_N = 1`. Here `ε_p` is the crystalline Hasse invariant
  of the Tate part. The alien parity is a local `p`-adic statement of the kind Ancona–Marmora compute for CM-liftable
  varieties. At the 77 hypergeometric walls it holds (`AlienHodgeWalls`).

**The AHM conjecture at the two summits.**

* `pos_of_blocks` — positivity on orthogonal blocks gives positivity on their sum. The Tate classes of `H⁴` split
  orthogonally into Frobenius blocks (`RSLKernel.selfadjoint_orth`), so the Alien Hodge symbol law (ASL) on every
  block, through `AlienHodge.asl_hr`, gives the arithmetic summit `A4`.
* `diag_triple`, `lambda_diag` — **the diagonal `sl₂`.** Take two `sl₂`-triples whose members commute pairwise: the
  relative Lefschetz operator of a fibration and the pulled-back base class, on the perverse decomposition
  (de Cataldo–Migliorini). Their sums form an `sl₂`-triple. If both duals are algebraic, so is the dual of the total
  Lefschetz operator. This is the form of the geometric half of the conjecture (ALR): the relative `Λ` and the base `Λ`
  are algebraic, which gives `B` for the total space.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GaiMua.Research.StandardConjectures.AlienHodgeII

open GaiMua.Base.Hilbert GaiMua.Base.ModFour GaiMua.Research.StandardConjectures.AlienHodge

/-! ## Signs -/

theorem legendre_pm (u : ℤ) (p : ℕ) : GaiMua.Attack.legendre u p = 1 ∨ GaiMua.Attack.legendre u p = -1 := by
  unfold GaiMua.Attack.legendre
  split <;> simp

theorem sgn_pm (b : Bool) : GaiMua.Attack.sgn b = 1 ∨ GaiMua.Attack.sgn b = -1 := by
  cases b <;> simp [GaiMua.Attack.sgn]

theorem pm_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

/-- The checker's Hilbert symbol is a sign. -/
theorem hilbert_pm (a b : ℤ) (p : ℕ) : GaiMua.Attack.hilbert a b p = 1 ∨ GaiMua.Attack.hilbert a b p = -1 := by
  unfold GaiMua.Attack.hilbert
  dsimp only
  split
  · exact sgn_pm _
  · refine pm_mul (pm_mul (sgn_pm _) ?_) ?_
    · split
      · exact legendre_pm _ _
      · exact Or.inl rfl
    · split
      · exact legendre_pm _ _
      · exact Or.inl rfl

theorem prod_pm {S : Finset ℕ} (g : ℕ → ℤ) (h : ∀ p ∈ S, g p = 1 ∨ g p = -1) :
    (∏ p ∈ S, g p) = 1 ∨ (∏ p ∈ S, g p) = -1 :=
  Finset.prod_induction _ (fun x => x = 1 ∨ x = -1) (fun _ _ ha hb => pm_mul ha hb) (Or.inl rfl) h

theorem list_prod_pm : ∀ l : List ℤ, (∀ x ∈ l, x = 1 ∨ x = -1) → l.prod = 1 ∨ l.prod = -1
  | [], _ => Or.inl rfl
  | x :: rest, h => by
    rw [List.prod_cons]
    exact pm_mul (h x List.mem_cons_self) (list_prod_pm rest fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The checker's Hasse invariant is a sign. -/
theorem hasse_pm : ∀ (f : List ℤ) (p : ℕ), GaiMua.Attack.hasse f p = 1 ∨ GaiMua.Attack.hasse f p = -1
  | [], _ => Or.inl rfl
  | a :: rest, p => by
    rw [hasse_cons]
    refine pm_mul ?_ (hasse_pm rest p)
    unfold row
    exact list_prod_pm _ fun x hx => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      exact hilbert_pm a b p

theorem hInf_pm (a b : ℤ) : hInf a b = 1 ∨ hInf a b = -1 := by
  unfold hInf; split <;> simp

theorem hasseInf_pm : ∀ f : List ℤ, hasseInf f = 1 ∨ hasseInf f = -1
  | [] => Or.inl rfl
  | a :: rest => by
    simp only [hasseInf]
    refine pm_mul ?_ (hasseInf_pm rest)
    unfold rowInf
    exact list_prod_pm _ fun x hx => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      exact hInf_pm a b

/-- `x y = 1` for signs gives `y = x`. -/
theorem eq_of_mul_eq_one {x y : ℤ} (hx : x = 1 ∨ x = -1) (h : x * y = 1) : y = x := by
  rcases hx with rfl | rfl
  · simpa using h
  · have : y = -1 := by linarith
    exact this

/-! ## The product of the κ's -/

/-- `κ_ℓ = ε_ℓ(V_B) ε_ℓ(N) (d_A, d_N)_ℓ` for diagonal integral representatives `dV`, `dN` and the discriminants. -/
def kappa (dV dN : List ℤ) (dA dNd : ℤ) (l : ℕ) : ℤ :=
  GaiMua.Attack.hasse dV l * GaiMua.Attack.hasse dN l * GaiMua.Attack.hilbert dA dNd l

/-- `κ_∞`, read off the signatures. -/
def kappaInf (dV dN : List ℤ) (dA dNd : ℤ) : ℤ := hasseInf dV * hasseInf dN * hInf dA dNd

theorem kappa_pm (dV dN : List ℤ) (dA dNd : ℤ) (l : ℕ) : kappa dV dN dA dNd l = 1 ∨ kappa dV dN dA dNd l = -1 :=
  pm_mul (pm_mul (hasse_pm _ _) (hasse_pm _ _)) (hilbert_pm _ _ _)

theorem kappaInf_pm (dV dN : List ℤ) (dA dNd : ℤ) : kappaInf dV dN dA dNd = 1 ∨ kappaInf dV dN dA dNd = -1 :=
  pm_mul (pm_mul (hasseInf_pm _) (hasseInf_pm _)) (hInf_pm _ _)

/-- **The product formula for the κ's**: `∏_{ℓ ∈ S} κ_ℓ = κ_∞`. -/
theorem kappa_formula {S : Finset ℕ} {dV dN : List ℤ} {dA dNd : ℤ} (hV : GoodAll S dV) (hN : GoodAll S dN)
    (hV0 : ∀ a ∈ dV, a ≠ 0) (hN0 : ∀ a ∈ dN, a ≠ 0) (hA0 : dA ≠ 0) (hD0 : dNd ≠ 0) (hAD : Good S dA dNd) :
    ∏ l ∈ S, kappa dV dN dA dNd l = kappaInf dV dN dA dNd := by
  have f1 := hasse_formula hV hV0 dV fun a h => h
  have f2 := hasse_formula hN hN0 dN fun a h => h
  have f3 := product_formula hA0 hD0 hAD
  unfold prodS at f3
  have e1 := eq_of_mul_eq_one (hasseInf_pm dV) f1
  have e2 := eq_of_mul_eq_one (hasseInf_pm dN) f2
  have e3 := eq_of_mul_eq_one (hInf_pm dA dNd) f3
  unfold kappa kappaInf
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, e1, e2, e3]

/-- `∏_{ℓ ∈ S, ℓ ≠ p₀} κ_ℓ = κ_∞ κ_{p₀}`. -/
theorem kappa_erase {S : Finset ℕ} {p₀ : ℕ} (hp₀ : p₀ ∈ S) {dV dN : List ℤ} {dA dNd : ℤ}
    (h : ∏ l ∈ S, kappa dV dN dA dNd l = kappaInf dV dN dA dNd) :
    ∏ l ∈ S.erase p₀, kappa dV dN dA dNd l = kappaInf dV dN dA dNd * kappa dV dN dA dNd p₀ := by
  rw [← h, ← Finset.mul_prod_erase S _ hp₀]
  have hs := sign_sq (kappa_pm dV dN dA dNd p₀)
  set P := ∏ l ∈ S.erase p₀, kappa dV dN dA dNd l
  rw [mul_comm (kappa dV dN dA dNd p₀) P, mul_assoc, hs, mul_one]

/-! ## The general wall theorem -/

/-- **The general wall theorem.** For a fourfold with a lift: an algebraic class of value `r` in the binary Tate block
`V⁺` is positive if and only if the Alien Hodge condition holds for the transcendental block, provided the alien
parity at `p₀` holds. The latter is local at `p₀` and `∞` and replaces the finite product of `AlienHodge.wall_equiv`.
-/
theorem hr_iff_ahc_local {r rL dA : ℤ} (hr : r ≠ 0) (hL : 0 < rL) (hdA : 0 < dA) {S : Finset ℕ} {p₀ : ℕ}
    (hp₀ : p₀ ∈ S) (hS : Good S r (r * (dA * rL))) (hSL : Good S rL (dA * rL)) {dV dN : List ℤ} {dNd : ℤ}
    (hV : GoodAll S dV) (hN : GoodAll S dN) (hV0 : ∀ a ∈ dV, a ≠ 0) (hN0 : ∀ a ∈ dN, a ≠ 0) (hD0 : dNd ≠ 0)
    (hAD : Good S dA dNd) (εA εV η : ℕ → ℤ) (εp sN : ℤ)
    (hVloc : ∀ p ∈ S, εV p = GaiMua.Attack.hasse [r, r * (dA * rL)] p)
    (hAV : ∀ p ∈ S, εA p = εV p * GaiMua.Attack.hilbert rL (dA * rL) p)
    (hsN : sN = 1 ∨ sN = -1) (hη : ∀ ℓ ∈ S.erase p₀, η ℓ = 1 ∨ η ℓ = -1)
    (hA : ∀ ℓ ∈ S.erase p₀, εA ℓ = kappa dV dN dA dNd ℓ * η ℓ) (hp : εA p₀ = εp)
    (parity : kappaInf dV dN dA dNd * kappa dV dN dA dNd p₀ * εp * sN = 1) :
    0 < r ↔ AHC_W S p₀ η sN := by
  have hk := kappa_erase hp₀ (kappa_formula hV hN hV0 hN0 hdA.ne' hD0 hAD)
  refine wall_hr_iff_ahc hr hL hdA hp₀ hS hSL εA εV (kappa dV dN dA dNd) η εp sN hVloc hAV hsN hη hA hp ?_
  rw [hk]
  exact parity

/-! ## The arithmetic summit from the symbol law: orthogonal blocks -/

/-- **Positivity on orthogonal blocks.** A form that is the sum of a positive definite form on each factor is
positive definite on the product. -/
theorem pos_of_blocks {U₁ U₂ : Type*} [Zero U₁] [Zero U₂] (q₁ : U₁ → ℚ) (q₂ : U₂ → ℚ) (h0₁ : q₁ 0 = 0)
    (h0₂ : q₂ 0 = 0) (h₁ : ∀ u, u ≠ 0 → 0 < q₁ u) (h₂ : ∀ u, u ≠ 0 → 0 < q₂ u) :
    ∀ x : U₁ × U₂, x ≠ 0 → 0 < q₁ x.1 + q₂ x.2 := by
  rintro ⟨u, v⟩ hx
  by_cases hu : u = 0
  · have hv : v ≠ 0 := fun hv => hx (by simp [hu, hv])
    rw [hu, h0₁, zero_add]; exact h₂ v hv
  · by_cases hv : v = 0
    · rw [hv, h0₂, add_zero]; exact h₁ u hu
    · exact add_pos (h₁ u hu) (h₂ v hv)

/-! ## The geometric summit: the diagonal `sl₂` -/

section Diagonal

attribute [local instance] LieRing.ofAssociativeRing

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Two commuting `sl₂`-triples give a diagonal triple.** -/
theorem diag_triple {h₁ e₁ f₁ h₂ e₂ f₂ : Module.End K V} (t₁ : IsSl2Triple h₁ e₁ f₁) (t₂ : IsSl2Triple h₂ e₂ f₂)
    (hne : h₁ + h₂ ≠ 0) (c1 : ⁅e₁, f₂⁆ = 0) (c2 : ⁅e₂, f₁⁆ = 0) (c3 : ⁅h₁, e₂⁆ = 0) (c4 : ⁅h₂, e₁⁆ = 0)
    (c5 : ⁅h₁, f₂⁆ = 0) (c6 : ⁅h₂, f₁⁆ = 0) :
    IsSl2Triple (h₁ + h₂) (e₁ + e₂) (f₁ + f₂) where
  h_ne_zero := hne
  lie_e_f := by rw [add_lie, lie_add, lie_add, t₁.lie_e_f, t₂.lie_e_f, c1, c2, add_zero, zero_add]
  lie_h_e_nsmul := by
    rw [add_lie, lie_add, lie_add, t₁.lie_h_e_nsmul, t₂.lie_h_e_nsmul, c3, c4, add_zero, zero_add, smul_add]
  lie_h_f_nsmul := by
    rw [add_lie, lie_add, lie_add, t₁.lie_h_f_nsmul, t₂.lie_h_f_nsmul, c5, c6, add_zero, zero_add, smul_add,
      neg_add]

/-- **ALR ⇒ B.** If the total Lefschetz operator is the sum `e₁ + e₂` of two commuting Lefschetz operators (the relative
one and the pulled-back base class), with grading `h₁ + h₂`, and both duals `f₁`, `f₂` are algebraic, then the dual
of the total Lefschetz operator is algebraic. -/
theorem lambda_diag {h₁ e₁ f₁ h₂ e₂ f₂ f : Module.End K V} (t₁ : IsSl2Triple h₁ e₁ f₁) (t₂ : IsSl2Triple h₂ e₂ f₂)
    (hne : h₁ + h₂ ≠ 0) (c1 : ⁅e₁, f₂⁆ = 0) (c2 : ⁅e₂, f₁⁆ = 0) (c3 : ⁅h₁, e₂⁆ = 0) (c4 : ⁅h₂, e₁⁆ = 0)
    (c5 : ⁅h₁, f₂⁆ = 0) (c6 : ⁅h₂, f₁⁆ = 0) (t : IsSl2Triple (h₁ + h₂) (e₁ + e₂) f)
    (A : Subalgebra K (Module.End K V)) (hf₁ : f₁ ∈ A) (hf₂ : f₂ ∈ A) : f ∈ A := by
  have := lambda_unique t (diag_triple t₁ t₂ hne c1 c2 c3 c4 c5 c6)
  rw [this]
  exact A.add_mem hf₁ hf₂

end Diagonal

/-! ## Nonempty instances (G-NONVACUOUS) -/

/-- `kappa_formula` on the trivial data: `S = {2}`, all forms `⟨1⟩`. -/
theorem kappa_nonvacuous : ∏ l ∈ ({2} : Finset ℕ), kappa [1] [1] 1 1 l = kappaInf [1] [1] 1 1 := by
  decide

/-- `pos_of_blocks` on `ℚ × ℚ` with the squares. -/
theorem blocks_nonvacuous : ∀ x : ℚ × ℚ, x ≠ 0 → 0 < x.1 ^ 2 + x.2 ^ 2 :=
  pos_of_blocks (fun u : ℚ => u ^ 2) (fun u : ℚ => u ^ 2) (by norm_num) (by norm_num)
    (fun u hu => by positivity) (fun u hu => by positivity)

end GaiMua.Research.StandardConjectures.AlienHodgeII
