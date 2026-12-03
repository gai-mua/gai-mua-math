import GaiMua.Research.StandardConjectures.Models

/-!
# The lift edge: Hodge type descends along a specialization (M5, P3.3; route M A-M3, Milne's polarization lift)

Let `R̃` be the numerical ring of a lifting of `(X, L)` to characteristic 0 and `R` that of `X` over `F̄_p`, and
`sp : R̃ → R` the specialization of cycles: a ring map preserving the grading, `L` and the degree. Intersection numbers
are preserved, so `sp` is injective on numerical classes and primitivity is reflected.

* `sp_injective` — `sp` is injective on each graded piece `gr k`, `k ≤ d` (numerical nondegeneracy of `R̃`);
* `prim_reflect` — a lift of a primitive class is primitive;
* `hodge_of_classwise_lift` — **per-class lifting suffices**: if every nonzero primitive class of codimension `n`
  of `X` is the specialization of a class of codimension `n` on *some* lifting where the Hodge-type form is positive
  (in characteristic 0: Hodge–Riemann, a literature input), then the Hodge-type conjecture holds for `X` in
  codimension `n`;
* `hodge_of_specialization` — the same with one lifting for all classes.

So the arithmetic summit is reduced to the classes that do not lift: the frontier of A4 is the non-liftable
primitive classes of codimension 2. (For divisor products this frontier is closed in every characteristic by
`Wick.engine_conjecture` and `Fujiki.fujiki_hodge_of_index`, without any lifting.)
-/

namespace GaiMua.Research.StandardConjectures

namespace NRing

/-- A specialization of numerical rings. -/
structure Spec (Rt R : NRing) where
  sp : Rt.A →+* R.A
  lin : ∀ (c : ℚ) (a : Rt.A), sp (c • a) = c • sp a
  hd : Rt.d = R.d
  hgr : ∀ k a, a ∈ Rt.gr k → sp a ∈ R.gr k
  hL : sp Rt.L = R.L
  hdeg : ∀ a, R.deg (sp a) = Rt.deg a

variable {Rt R : NRing}

theorem Spec.sp_injective (s : Spec Rt R) (k : ℕ) (hk : k ≤ Rt.d) (x : Rt.A) (hx : x ∈ Rt.gr k)
    (h0 : s.sp x = 0) : x = 0 := by
  apply Rt.num k hk x hx
  intro b _
  rw [← s.hdeg, map_mul, h0, zero_mul, map_zero]

theorem Spec.prim_reflect (s : Spec Rt R) (n : ℕ) (hn : 1 ≤ n) (a : Rt.A) (ha : a ∈ Rt.gr n)
    (hp : R.prim n (s.sp a)) : Rt.prim n a := by
  refine ⟨ha, ?_⟩
  have hgrL : ∀ m, Rt.L ^ m * a ∈ Rt.gr (m + n) := by
    intro m
    induction m with
    | zero => simpa using ha
    | succ m ih =>
      have := Rt.mul_gr 1 (m + n) Rt.L (Rt.L ^ m * a) Rt.L_gr ih
      rw [show 1 + (m + n) = m + 1 + n by ring, ← mul_assoc, ← pow_succ'] at this
      exact this
  by_cases hk : Rt.d + 1 - 2 * n + n ≤ Rt.d
  · apply s.sp_injective _ hk _ (hgrL _)
    rw [map_mul, map_pow, s.hL, s.hd]
    exact hp.2
  · -- above the top degree the piece is zero
    have : Rt.gr (Rt.d + 1 - 2 * n + n) = ⊥ := Rt.top _ (by omega)
    have h := hgrL (Rt.d + 1 - 2 * n)
    rw [this] at h
    exact (Submodule.mem_bot ℚ).mp h

theorem Spec.q_eq (s : Spec Rt R) (n : ℕ) (a b : Rt.A) : R.q n (s.sp a) (s.sp b) = Rt.q n a b := by
  simp only [q, ← s.hd, ← map_mul, ← map_pow, ← s.hL, s.hdeg]

/-- **Per-class lifting suffices.** -/
theorem hodge_of_classwise_lift (n : ℕ) (hn : 1 ≤ n)
    (lift : ∀ a, R.prim n a → a ≠ 0 → ∃ (Rt : NRing) (s : Spec Rt R) (at' : Rt.A),
      at' ∈ Rt.gr n ∧ s.sp at' = a ∧ Rt.HodgeType n) : R.HodgeType n := by
  intro h2n a ha ha0
  obtain ⟨Rt, s, at', hgr, hsp, hHt⟩ := lift a ha ha0
  have hp : Rt.prim n at' := s.prim_reflect n hn at' hgr (by rw [hsp]; exact ha)
  have hne : at' ≠ 0 := fun h => ha0 (by rw [← hsp, h, map_zero])
  have := hHt (by rw [s.hd]; exact h2n) at' hp hne
  rw [← hsp, s.q_eq]
  exact this

/-- **One lifting for all classes.** -/
theorem hodge_of_specialization (s : Spec Rt R) (n : ℕ) (hn : 1 ≤ n)
    (hsurj : ∀ a ∈ R.gr n, ∃ at' ∈ Rt.gr n, s.sp at' = a) (hHt : Rt.HodgeType n) : R.HodgeType n :=
  hodge_of_classwise_lift n hn fun a ha _ => by
    obtain ⟨at', h1, h2⟩ := hsurj a ha.1
    exact ⟨Rt, s, at', h1, h2, hHt⟩

/-- The identity specialization. -/
def specId (R : NRing) : Spec R R := ⟨RingHom.id _, fun _ _ => rfl, rfl, fun _ _ h => h, rfl, fun _ => rfl⟩

end NRing

/-- **Nonempty instance (G-NONVACUOUS):** the hypotheses of `hodge_of_specialization` hold for the identity
specialization of the numerical ring of `ℙ¹ × ℙ¹`. -/
theorem spec_nonvacuous : S.HodgeType 1 :=
  NRing.hodge_of_specialization (NRing.specId S) 1 le_rfl (fun a ha => ⟨a, ha, rfl⟩) S_hodge1

end GaiMua.Research.StandardConjectures
