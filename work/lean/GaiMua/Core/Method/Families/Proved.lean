module

public import Mathlib.NumberTheory.SiegelsLemma
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order
public import GaiMua.Core.Method.Families.Stated

/-!
# The four families of M2.6, proved (M3-7)

The soundness statements of `GaiMua.Core.Method.Families.Stated` are proved here, each as the `sound` field of a
`Skeleton` (`[GM-MCL-001]`), with the negative control of every role whose certificate has content in the family's
simplest world (`[GM-MCL-007]`). A role whose certificate is `True` there (the local solutions and the gluing
principle for functions on a set, the dichotomy and the counting of an abstract increment, the limit and the transfer
of propositional valuations) carries content only in the worlds that instantiate it, and has no negative control in
this world.

* **LocalGlobal** (`LocalGlobal.sound`): local functions on a cover that agree on overlaps glue to one global function.
* **Density** (`Density.sound`): a density in `[0, 1]` rising by `η > 0` at every step where the configuration is
  absent finds it within `⌈1/η⌉` steps.
* **Pigeonhole** (`Pigeonhole.sound`): Siegel's lemma, from Mathlib's `Int.Matrix.exists_ne_zero_int_vec_norm_le`
  (Barroero–Capuano–Turchet), with the case of no equation done directly.
* **Compactness** (`Compactness.sound`): the compactness theorem of propositional logic, from the compactness of
  `α → Bool` (Tychonoff) and the closedness of each formula's set of models.
-/

@[expose] public section

namespace GaiMua.Method

/-! ## LocalGlobal -/

namespace LocalGlobal

theorem glue (i : Inst) (hcov : ⋃ j, i.U j = Set.univ)
    (hcomp : ∀ j k (x : i.X) (hj : x ∈ i.U j) (hk : x ∈ i.U k), i.s j ⟨x, hj⟩ = i.s k ⟨x, hk⟩) : concl i := by
  have hmem : ∀ x : i.X, ∃ j, x ∈ i.U j := fun x => Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
  refine ⟨fun x => i.s (hmem x).choose ⟨x, (hmem x).choose_spec⟩, fun j x => ?_⟩
  exact hcomp _ _ _ _ _

def skeleton : Skeleton Inst where
  decl := Library.localGlobal
  certs := certs
  certs_length := certs_length
  concl := concl
  sound i h := by
    obtain ⟨hcov, -, hcomp, -⟩ := certified4.1 h
    exact glue i hcov hcomp

/-- **Soundness of the local-to-global method** in the world of functions on a set. -/
@[gaimua_req "GM-MCL-001"]
theorem sound : SoundStatement := fun i h => skeleton.apply i h

/-- The cover is necessary: an empty family covers nothing, and with no value available no global function exists. -/
@[gaimua_req "GM-MCL-007"]
theorem necessary_cover : skeleton.Necessary (skeleton.role 0) := by
  refine ⟨⟨Bool, Empty, Unit, fun _ => ∅, fun _ x => absurd x.2 (Set.notMem_empty x.1)⟩, fun r hr => ?_, ?_⟩
  · fin_cases r
    · exact absurd rfl hr
    · trivial
    · intro j k x hj; simp at hj
    · trivial
  · rintro ⟨g, -⟩; exact (g true).elim

/-- Overlap compatibility is necessary: two charts covering one point with different values. -/
@[gaimua_req "GM-MCL-007"]
theorem necessary_compatibility : skeleton.Necessary (skeleton.role 2) := by
  refine ⟨⟨Unit, Bool, Bool, fun _ => Set.univ, fun j _ => j⟩, fun r hr => ?_, ?_⟩
  · fin_cases r
    · exact Set.iUnion_const Set.univ
    · trivial
    · exact absurd rfl hr
    · trivial
  · rintro ⟨g, hg⟩
    have h1 := hg true ⟨(), trivial⟩
    have h2 := hg false ⟨(), trivial⟩
    have : true = false := h1.symm.trans h2
    cases this

end LocalGlobal

/-! ## Density -/

namespace Density

theorem increment (i : Inst) (hη : 0 < i.η) (hinc : ∀ n, ¬ i.found n → i.density (n + 1) ≥ i.density n + i.η)
    (hb : ∀ n, 0 ≤ i.density n ∧ i.density n ≤ 1) : concl i := by
  by_contra hno
  have hnot : ∀ n : ℕ, (n : ℝ) ≤ ⌈1 / i.η⌉ → ¬ i.found n := fun n hn hf => hno ⟨n, hn, hf⟩
  have grow : ∀ k : ℕ, (k : ℝ) ≤ ⌈1 / i.η⌉ + 1 → i.density k ≥ i.density 0 + k * i.η := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) ≤ ⌈1 / i.η⌉ := by push_cast at hk; linarith
      have := hinc k (hnot k hk')
      have := ih (by linarith)
      push_cast
      linarith
  have h0 : (0 : ℤ) ≤ ⌈1 / i.η⌉ := Int.ceil_nonneg (le_of_lt (one_div_pos.mpr hη))
  obtain ⟨N, hN'⟩ : ∃ N : ℕ, (N : ℤ) = ⌈1 / i.η⌉ := ⟨_, Int.toNat_of_nonneg h0⟩
  have hN : ((N : ℕ) : ℝ) = ⌈1 / i.η⌉ := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hN'
    simpa using this
  have h1 := grow (N + 1) (by push_cast; linarith)
  have h2 : (1 / i.η) ≤ ⌈1 / i.η⌉ := Int.le_ceil _
  have h3 : ((N + 1 : ℕ) : ℝ) * i.η > 1 := by
    push_cast
    rw [hN]
    have : (1 / i.η) * i.η = 1 := by field_simp
    nlinarith
  have := (hb (N + 1)).2
  have := (hb 0).1
  linarith

def skeleton : Skeleton Inst where
  decl := Library.density
  certs := certs
  certs_length := certs_length
  concl := concl
  sound i h := by
    obtain ⟨-, -, ⟨hη, hinc⟩, hb⟩ := certified4.1 h
    exact increment i hη hinc hb

/-- **Soundness of the density-increment method.** -/
@[gaimua_req "GM-MCL-001"]
theorem sound : SoundStatement := fun i h => skeleton.apply i h

/-- The increment is necessary: a constant density never finds the configuration. -/
@[gaimua_req "GM-MCL-007"]
theorem necessary_increment : skeleton.Necessary (skeleton.role 2) := by
  refine ⟨⟨fun _ => 0, fun _ => False, 1⟩, fun r hr => ?_, ?_⟩
  · fin_cases r
    · trivial
    · trivial
    · exact absurd rfl hr
    · intro n; simp
  · rintro ⟨n, -, hf⟩; exact hf

/-- Termination is necessary: an unbounded density rising forever never finds the configuration. -/
@[gaimua_req "GM-MCL-007"]
theorem necessary_termination : skeleton.Necessary (skeleton.role 3) := by
  refine ⟨⟨fun n => n, fun _ => False, 1⟩, fun r hr => ?_, ?_⟩
  · fin_cases r
    · trivial
    · trivial
    · refine ⟨one_pos, fun n _ => ?_⟩; push_cast; linarith
    · exact absurd rfl hr
  · rintro ⟨n, -, hf⟩; exact hf

end Density

/-! ## Pigeonhole: Siegel's lemma -/

namespace Pigeonhole

open Matrix in
theorem siegel (i : Inst) (hN : 0 < i.N) (hMN : i.M < i.N) (hB : 1 ≤ i.B ∧ ∀ r c, |i.A r c| ≤ i.B) : concl i := by
  rcases Nat.eq_zero_or_pos i.M with hM | hM
  · -- no equation: a unit vector
    refine ⟨fun c => if c = ⟨0, hN⟩ then 1 else 0, fun h => ?_, fun r => absurd r.2 (by omega), fun c => ?_⟩
    · have := congrFun h ⟨0, hN⟩; simp at this
    · rw [hM]
      simp only [CharP.cast_eq_zero, zero_div, Real.rpow_zero]
      split_ifs <;> simp
  · let _ := Matrix.seminormedAddCommGroup (m := Fin i.M) (n := Fin i.N) (α := ℤ)
    have hc : Fintype.card (Fin i.M) < Fintype.card (Fin i.N) := by simpa using hMN
    have hm : 0 < Fintype.card (Fin i.M) := by simpa using hM
    obtain ⟨t, ht0, hAt, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le (Matrix.of i.A) hc hm
    refine ⟨t, ht0, fun r => ?_, fun c => ?_⟩
    · have := congrFun hAt r
      simpa [Matrix.mulVec, dotProduct] using this
    · have hAle : ‖Matrix.of i.A‖ ≤ (i.B : ℝ) := by
        rw [Matrix.norm_le_iff (by positivity)]
        intro r c'
        have := hB.2 r c'
        rw [Matrix.of_apply, Int.norm_eq_abs]
        exact_mod_cast this
      have hbase : (Fintype.card (Fin i.N) : ℝ) * max 1 ‖Matrix.of i.A‖ ≤ i.N * i.B := by
        simp only [Fintype.card_fin]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact max_le (by exact_mod_cast hB.1) hAle
      have hexp : (0 : ℝ) ≤ (Fintype.card (Fin i.M) : ℝ) / ((Fintype.card (Fin i.N) : ℝ) - Fintype.card (Fin i.M)) := by
        simp only [Fintype.card_fin]
        apply div_nonneg (by positivity)
        have : (i.M : ℝ) < i.N := by exact_mod_cast hMN
        linarith
      have hone : (1 : ℝ) ≤ (Fintype.card (Fin i.N) : ℝ) * max 1 ‖Matrix.of i.A‖ := by
        simp only [Fintype.card_fin]
        have : (1 : ℝ) ≤ i.N := by exact_mod_cast hN
        nlinarith [le_max_left (1 : ℝ) ‖Matrix.of i.A‖]
      calc (|t c| : ℝ) = ‖t c‖ := by rw [Int.norm_eq_abs]
        _ ≤ ‖t‖ := norm_le_pi_norm t c
        _ ≤ _ := hnorm
        _ ≤ ((i.N : ℝ) * i.B) ^ ((Fintype.card (Fin i.M) : ℝ) / ((Fintype.card (Fin i.N) : ℝ) - Fintype.card (Fin i.M))) :=
          Real.rpow_le_rpow (by linarith) hbase hexp
        _ = _ := by simp only [Fintype.card_fin]

def skeleton : Skeleton Inst where
  decl := Library.pigeonhole
  certs := certs
  certs_length := certs_length
  concl := concl
  sound i h := by
    obtain ⟨hN, hMN, hB⟩ := certified3.1 h
    exact siegel i hN hMN hB

/-- **Soundness of the pigeonhole method**: Siegel's lemma. -/
@[gaimua_req "GM-MCL-001"]
theorem sound : SoundStatement := fun i h => skeleton.apply i h

/-- More unknowns than equations is necessary: one equation `x = 0` in one unknown has only the zero solution. -/
@[gaimua_req "GM-MCL-007"]
theorem necessary_equations : skeleton.Necessary (skeleton.role 1) := by
  refine ⟨⟨1, 1, 1, fun _ _ => 1⟩, fun r hr => ?_, ?_⟩
  · fin_cases r
    · show 0 < 1; omega
    · exact absurd rfl hr
    · exact ⟨le_rfl, fun _ _ => by simp⟩
  · rintro ⟨x, hx, hsol, -⟩
    apply hx
    funext c
    have := hsol 0
    simp only [Fin.sum_univ_one, one_mul] at this
    rw [Subsingleton.elim c 0, this]
    rfl

end Pigeonhole

/-! ## Compactness -/

namespace Compactness

variable {α : Type}

theorem eval_continuous : ∀ f : Formula α, Continuous fun v : α → Bool => f.eval v
  | .atom a => continuous_apply a
  | .neg f => (continuous_of_discreteTopology (f := not)).comp (eval_continuous f)
  | .conj f g => by
    have := (eval_continuous f).prodMk (eval_continuous g)
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && p.2)).comp this

theorem models_closed (f : Formula α) : IsClosed {v : α → Bool | f.eval v = true} :=
  (isClosed_discrete {true}).preimage (eval_continuous f)

theorem compact (i : Inst) (hfin : ∀ Δ : Finset (Formula i.α), ↑Δ ⊆ i.Γ → ∃ v : i.α → Bool, ∀ f ∈ Δ, f.eval v = true) :
    concl i := by
  classical
  let Z : i.Γ → Set (i.α → Bool) := fun f => {v | f.1.eval v = true}
  have hne := isCompact_univ.inter_iInter_nonempty Z (fun f => models_closed f.1) fun u => by
    obtain ⟨v, hv⟩ := hfin (u.map ⟨Subtype.val, Subtype.val_injective⟩) (by
      intro f hf
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hf
      obtain ⟨g, -, rfl⟩ := hf
      exact g.2)
    refine ⟨v, Set.mem_univ v, Set.mem_iInter₂.mpr fun f hf => hv f.1 ?_⟩
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨f, hf, rfl⟩
  obtain ⟨v, -, hv⟩ := hne
  exact ⟨v, fun f hf => Set.mem_iInter.mp hv ⟨f, hf⟩⟩

def skeleton : Skeleton Inst where
  decl := Library.compactness
  certs := certs
  certs_length := certs_length
  concl := concl
  sound i h := by
    obtain ⟨hfin, -, -⟩ := certified3.1 h
    exact compact i hfin

/-- **Soundness of the compactness method**: the compactness theorem of propositional logic. -/
@[gaimua_req "GM-MCL-001"]
theorem sound : SoundStatement := fun i h => skeleton.apply i h

/-- Finite satisfiability is necessary: `a ∧ ¬a` has no model. -/
@[gaimua_req "GM-MCL-007"]
theorem necessary_finite_levels : skeleton.Necessary (skeleton.role 0) := by
  refine ⟨⟨Unit, {.conj (.atom ()) (.neg (.atom ()))}⟩, fun r hr => ?_, ?_⟩
  · fin_cases r
    · exact absurd rfl hr
    · trivial
    · trivial
  · rintro ⟨v, hv⟩
    have := hv _ rfl
    simp [Formula.eval] at this

end Compactness

end GaiMua.Method
