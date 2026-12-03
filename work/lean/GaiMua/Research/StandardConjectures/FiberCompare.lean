import GaiMua.Research.StandardConjectures.AbelianTransfer

/-!
# Fibre-functor comparison and bounded negativity (M5, plan v9 L5, L6; E27, E28)

* `fiber_compare` — **two realizations of the same classes**. Let `q₂(x, y) = q₁(Sx, Sy)` with `S` mapping the
  algebraic classes injectively into themselves (finite dimension). Then `q₁` and `q₂` are positive on them together.
  This is the form of Agugliaro's Theorem 6.9 (arXiv:2510.21562) used by the engine: two quadratic forms on one
  object whose comparison endomorphism `u = S^†S` has a self-adjoint square root preserving the classes. The
  square-root transfer `AbelianTransfer.sqrt_transfer` is the special case `q₂ = q₁(·, T·)`.
* `psd_nondeg_posDef` — a positive semidefinite symmetric form that is nondegenerate on `V` is positive definite.
* `bounded_negativity_iff` — **IUT-style scaling** (plan v9 L6). Let `Λ` be a set of integral classes, stable under
  multiplication by naturals, with a positive multiple of every class in `Λ`. For a symmetric nondegenerate form,
  positivity is equivalent to a lower bound `q z z ≥ −C` on `Λ`: `q(nz, nz) = n² q(z, z)` turns a bounded error into
  positivity. So A4 is a bounded-negativity statement on the lattice of integral primitive classes.
* `compare_nonvacuous`, `bounded_nonvacuous` — G-NONVACUOUS.
-/

namespace GaiMua.Research.StandardConjectures.FiberCompare

/-- **Fibre-functor comparison.** -/
theorem fiber_compare {V : Type*} [AddCommGroup V] [Module ℝ V] (q₁ q₂ : LinearMap.BilinForm ℝ V)
    (Alg : Submodule ℝ V) [FiniteDimensional ℝ Alg] (S : V →ₗ[ℝ] V) (hq : ∀ x y, q₂ x y = q₁ (S x) (S y))
    (hSAlg : ∀ x ∈ Alg, S x ∈ Alg) (hSinj : ∀ x ∈ Alg, S x = 0 → x = 0) :
    (∀ z ∈ Alg, z ≠ 0 → 0 < q₁ z z) ↔ (∀ z ∈ Alg, z ≠ 0 → 0 < q₂ z z) := by
  set SA : Alg →ₗ[ℝ] Alg :=
    { toFun := fun x => ⟨S x, hSAlg x x.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp } with hSA
  have hinj : Function.Injective SA := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have : S x = 0 := by
      have := congrArg Subtype.val hx
      simpa [hSA] using this
    exact Subtype.ext (hSinj x x.2 this)
  have hsurj : Function.Surjective SA := LinearMap.injective_iff_surjective.mp hinj
  constructor
  · intro h1 z hz h0
    rw [hq]
    refine h1 (S z) (hSAlg z hz) fun h => h0 (hSinj z hz h)
  · intro h2 z hz h0
    obtain ⟨x, hx⟩ := hsurj ⟨z, hz⟩
    have hxz : S x = z := by
      have := congrArg Subtype.val hx
      simpa [hSA] using this
    have hx0 : (x : V) ≠ 0 := by
      intro h
      apply h0
      rw [← hxz, h, map_zero]
    have := h2 x x.2 hx0
    rwa [hq, hxz] at this

/-- **Positive semidefinite and nondegenerate is positive definite.** -/
theorem psd_nondeg_posDef {V : Type*} [AddCommGroup V] [Module ℚ V] (q : LinearMap.BilinForm ℚ V)
    (hsym : ∀ x y, q x y = q y x) (hnd : ∀ v, (∀ w, q v w = 0) → v = 0) (hpsd : ∀ v, 0 ≤ q v v) :
    ∀ v, v ≠ 0 → 0 < q v v := by
  intro v hv
  rcases (hpsd v).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hv
    apply hnd
    intro w
    by_contra hb
    set a := q w w
    set b := q v w
    have ha : 0 ≤ a := hpsd w
    set t : ℚ := -b / (a + 1)
    have hexp : q (v + t • w) (v + t • w) = 2 * t * b + t ^ 2 * a := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hsym w v, ← h]
      ring
    have hnn := hpsd (v + t • w)
    rw [hexp] at hnn
    have ha1 : 0 < a + 1 := by linarith
    have ht : t * (a + 1) = -b := by
      simp only [t]
      field_simp
    have hb2 : 0 < b ^ 2 := by positivity
    nlinarith [sq_nonneg t, mul_nonneg ha (sq_nonneg t)]

/-- **Bounded negativity is positivity** (the scaling argument). -/
theorem bounded_negativity_iff {V : Type*} [AddCommGroup V] [Module ℚ V] (q : LinearMap.BilinForm ℚ V)
    (hsym : ∀ x y, q x y = q y x) (hnd : ∀ v, (∀ w, q v w = 0) → v = 0) (Λ : Set V)
    (hscale : ∀ z ∈ Λ, ∀ n : ℕ, (n : ℚ) • z ∈ Λ) (hmult : ∀ v, ∃ n : ℕ, 0 < n ∧ (n : ℚ) • v ∈ Λ) :
    (∃ C : ℚ, ∀ z ∈ Λ, -C ≤ q z z) ↔ ∀ v, v ≠ 0 → 0 < q v v := by
  constructor
  · rintro ⟨C, hC⟩
    apply psd_nondeg_posDef q hsym hnd
    intro v
    obtain ⟨n, hn, hv⟩ := hmult v
    by_contra hneg
    have hlt : q v v < 0 := not_le.mp hneg
    have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
    -- choose k with (k n)² · |q v v| > C
    obtain ⟨k, hk⟩ := exists_nat_gt ((C + 1) / (-(q v v)))
    have hz := hC ((k : ℚ) • ((n : ℚ) • v)) (hscale _ hv k)
    have hsq : q ((k : ℚ) • ((n : ℚ) • v)) ((k : ℚ) • ((n : ℚ) • v)) = ((k : ℚ) * n) ^ 2 * q v v := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hsq] at hz
    have hk0 : (0 : ℚ) ≤ k := by positivity
    have hpos : 0 < -(q v v) := by linarith
    have hk1 : (C + 1) < k * (-(q v v)) := by
      have := (div_lt_iff₀ hpos).mp hk
      linarith
    have hkn : (k : ℚ) ≤ (k : ℚ) * n := by nlinarith
    have hkk : (k : ℚ) ≤ ((k : ℚ) * n) ^ 2 := by
      rcases (Nat.eq_zero_or_pos k) with h0 | h0
      · subst h0; simp
      · have : (1 : ℚ) ≤ k := by exact_mod_cast h0
        nlinarith
    nlinarith
  · intro h
    refine ⟨0, fun z _ => ?_⟩
    by_cases hz : z = 0
    · simp [hz]
    · linarith [h z hz]

/-- **Nonempty instance (G-NONVACUOUS)** of `fiber_compare`: `V = ℝ`, `q₁ = xy`, `q₂ = 4xy`, `S = 2`. -/
theorem compare_nonvacuous :
    (∀ z ∈ (⊤ : Submodule ℝ ℝ), z ≠ 0 → 0 < LinearMap.mul ℝ ℝ z z) ↔
      (∀ z ∈ (⊤ : Submodule ℝ ℝ), z ≠ 0 → 0 < ((4 : ℝ) • LinearMap.mul ℝ ℝ) z z) :=
  fiber_compare (LinearMap.mul ℝ ℝ) ((4 : ℝ) • LinearMap.mul ℝ ℝ) ⊤ ((2 : ℝ) • LinearMap.id)
    (fun x y => by simp; ring) (fun _ _ => trivial) (fun x _ h => by simpa using h)

/-- **Nonempty instance (G-NONVACUOUS)** of `bounded_negativity_iff`: `V = ℚ`, `q = xy`, `Λ = ℤ`. -/
theorem bounded_nonvacuous : ∀ v : ℚ, v ≠ 0 → 0 < LinearMap.mul ℚ ℚ v v := by
  refine (bounded_negativity_iff (LinearMap.mul ℚ ℚ) (fun x y => by simp [mul_comm])
    (fun v hv => by simpa using hv 1) (Set.range (Int.cast : ℤ → ℚ)) ?_ ?_).mp ⟨0, ?_⟩
  · rintro _ ⟨m, rfl⟩ n
    exact ⟨n * m, by push_cast; simp [smul_eq_mul]⟩
  · intro v
    refine ⟨v.den, v.den_pos, v.num, ?_⟩
    rw [smul_eq_mul, mul_comm]
    exact_mod_cast (Rat.mul_den_eq_num v).symm
  · rintro _ ⟨m, rfl⟩
    simp only [neg_zero, LinearMap.mul_apply']
    exact mul_self_nonneg _

end GaiMua.Research.StandardConjectures.FiberCompare
