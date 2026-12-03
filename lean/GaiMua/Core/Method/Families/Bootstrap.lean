module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Iterate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import GaiMua.Core.Method.Library

/-!
# The bootstrap family

**Continuity argument.** A quantity `f(t)` along a deformation `t ∈ [0, 1]` is continuous, starts at or below an
improved level `K′`, and the bootstrap hypothesis `f(t) ≤ K` implies the improvement `f(t) ≤ K′` with `K′ < K`.
Then `f(t) ≤ K′` everywhere: if `f(t) > K′` somewhere then `f(t) > K`, and the intermediate value theorem gives a
point where `f = K`, where the improvement applies and contradicts `K′ < K`.

**Discrete bootstrap.** A monotone improvement map `T`, a start `x₀ ≤ T x₀` and a level `U` that `T` preserves:
the iterates increase and are bounded, so they converge to their supremum `L`; if `T` is continuous, `T L = L`.

* `continuity_sound`, `discrete_sound`: the soundness metatheorems (`[GM-MCL-001]`).
* `continuity_necessary`, `discrete_necessary` (`[GM-MCL-007]`): every role has a negative control — a jump
  (no continuity), a start above the level, no improvement; a non-monotone oscillation `0, 1, 0, 1, …`, a start
  above its image, an unbounded translation, a map with a jump at the limit of its iterates.
-/

@[expose] public section

open Set Filter Topology

namespace GaiMua.Method.Bootstrap

/-! ## The continuity argument -/

structure ContInst where
  f : ℝ → ℝ
  K : ℝ
  K' : ℝ

def k0 (i : ContInst) : Prop := ContinuousOn i.f (Icc 0 1)
def k1 (i : ContInst) : Prop := i.f 0 ≤ i.K'
def k2 (i : ContInst) : Prop := i.K' < i.K ∧ ∀ t ∈ Icc (0 : ℝ) 1, i.f t ≤ i.K → i.f t ≤ i.K'

theorem continuity_core (f : ℝ → ℝ) (K K' : ℝ) (hc : ContinuousOn f (Icc 0 1)) (h0 : f 0 ≤ K') (hlt : K' < K)
    (himp : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ K → f t ≤ K') : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ K' := by
  intro t ht
  by_contra hgt
  push Not at hgt
  have hK : K < f t := by
    by_contra hle
    push Not at hle
    exact absurd (himp t ht hle) (not_le.2 hgt)
  have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht.1 (hc.mono hsub) ⟨by linarith, hK.le⟩
  have := himp s (hsub hs) hfs.le
  linarith

def continuity : Skeleton ContInst where
  decl := Library.bootstrapContinuity
  certs i := [k0 i, k1 i, k2 i]
  certs_length _ := rfl
  concl i := ∀ t ∈ Icc (0 : ℝ) 1, i.f t ≤ i.K'
  sound i h := by
    obtain ⟨hc, h0, hlt, himp⟩ := certified3.1 h
    exact continuity_core i.f i.K i.K' hc h0 hlt himp

/-- **Soundness of the continuity argument.** -/
@[gaimua_req "GM-MCL-001"]
theorem continuity_sound (i : ContInst) (h : continuity.Certified i) : ∀ t ∈ Icc (0 : ℝ) 1, i.f t ≤ i.K' :=
  continuity.apply i h

/-- The jump of the negative control of the continuity role. -/
noncomputable def jump (t : ℝ) : ℝ := if t < 1 / 2 then 0 else 10

/-- **Every role of the continuity argument is necessary.** -/
@[gaimua_req "GM-MCL-007"]
theorem continuity_necessary : AllNecessary continuity := by
  intro r
  match r with
  | ⟨0, _⟩ =>
    refine ⟨⟨jump, 5, 1⟩, fun r' hr => ?_, fun h => ?_⟩
    · match r' with
      | ⟨0, _⟩ => exact absurd rfl hr
      | ⟨1, _⟩ => exact show k1 _ by simp [k1, jump]
      | ⟨2, _⟩ =>
        refine show k2 _ from ⟨by norm_num, fun t _ ht => ?_⟩
        by_cases hlt : t < 1 / 2
        · simp only [jump, ite_eq_left hlt]; norm_num
        · simp only [jump, ite_eq_right hlt] at ht; norm_num at ht
    · have := h 1 ⟨zero_le_one, le_rfl⟩
      norm_num [jump] at this
  | ⟨1, _⟩ =>
    refine ⟨⟨fun _ => 10, 5, 1⟩, fun r' hr => ?_, fun h => ?_⟩
    · match r' with
      | ⟨0, _⟩ => exact show k0 _ from continuousOn_const
      | ⟨1, _⟩ => exact absurd rfl hr
      | ⟨2, _⟩ => exact show k2 _ from ⟨by norm_num, fun _ _ ht => by norm_num at ht⟩
    · have := h 0 ⟨le_rfl, zero_le_one⟩
      norm_num at this
  | ⟨2, _⟩ =>
    refine ⟨⟨fun t => 3 * t, 5, 1⟩, fun r' hr => ?_, fun h => ?_⟩
    · match r' with
      | ⟨0, _⟩ => exact show k0 _ from (continuous_const.mul continuous_id).continuousOn
      | ⟨1, _⟩ => exact show k1 _ by norm_num [k1]
      | ⟨2, _⟩ => exact absurd rfl hr
    · have := h 1 ⟨zero_le_one, le_rfl⟩
      norm_num at this

/-! ## The discrete bootstrap -/

structure DiscInst where
  T : ℝ → ℝ
  x₀ : ℝ
  U : ℝ

def d0 (i : DiscInst) : Prop := Monotone i.T
def d1 (i : DiscInst) : Prop := i.x₀ ≤ i.T i.x₀
def d2 (i : DiscInst) : Prop := i.x₀ ≤ i.U ∧ ∀ x ≤ i.U, i.T x ≤ i.U
def d3 (i : DiscInst) : Prop := Continuous i.T

/-- The conclusion: the iterates converge to a fixed point between the start and the level. -/
def FixedLimit (T : ℝ → ℝ) (x₀ U : ℝ) : Prop :=
  ∃ L, Tendsto (fun n => T^[n] x₀) atTop (𝓝 L) ∧ T L = L ∧ x₀ ≤ L ∧ L ≤ U

theorem iterate_mono (T : ℝ → ℝ) (x₀ : ℝ) (hm : Monotone T) (h0 : x₀ ≤ T x₀) :
    Monotone fun n => T^[n] x₀ := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' T (n + 1)]
    exact hm ih

theorem iterate_le (T : ℝ → ℝ) (x₀ U : ℝ) (h0 : x₀ ≤ U) (hU : ∀ x ≤ U, T x ≤ U) : ∀ n, T^[n] x₀ ≤ U := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih => rw [Function.iterate_succ_apply']; exact hU _ ih

theorem discrete_core (T : ℝ → ℝ) (x₀ U : ℝ) (hm : Monotone T) (h0 : x₀ ≤ T x₀) (hxU : x₀ ≤ U)
    (hU : ∀ x ≤ U, T x ≤ U) (hc : Continuous T) : FixedLimit T x₀ U := by
  set x := fun n => T^[n] x₀ with hx
  have hmono : Monotone x := iterate_mono T x₀ hm h0
  have hbdd : BddAbove (range x) := ⟨U, by rintro _ ⟨n, rfl⟩; exact iterate_le T x₀ U hxU hU n⟩
  have hlim : Tendsto x atTop (𝓝 (⨆ n, x n)) := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ n, x n
  have h1 : Tendsto (fun n => x (n + 1)) atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => T (x n)) atTop (𝓝 (T L)) := (hc.tendsto L).comp hlim
  have heq : (fun n => x (n + 1)) = fun n => T (x n) := by
    funext n; simp only [hx, Function.iterate_succ_apply']
  rw [heq] at h1
  refine ⟨L, hlim, tendsto_nhds_unique h2 h1, ?_, ?_⟩
  · have := le_ciSup hbdd 0
    simpa [hx] using this
  · exact ciSup_le fun n => iterate_le T x₀ U hxU hU n

def discrete : Skeleton DiscInst where
  decl := Library.bootstrapDiscrete
  certs i := [d0 i, d1 i, d2 i, d3 i]
  certs_length _ := rfl
  concl i := FixedLimit i.T i.x₀ i.U
  sound i h := by
    obtain ⟨hm, h0, ⟨hxU, hU⟩, hc⟩ := certified4.1 h
    exact discrete_core i.T i.x₀ i.U hm h0 hxU hU hc

/-- **Soundness of the discrete bootstrap.** -/
@[gaimua_req "GM-MCL-001"]
theorem discrete_sound (i : DiscInst) (h : discrete.Certified i) : FixedLimit i.T i.x₀ i.U :=
  discrete.apply i h

/-! ### Negative controls of the discrete bootstrap -/

/-- A non-monotone continuous map whose iterates from `0` oscillate `0, 1, 0, 1, …`. -/
def tent (x : ℝ) : ℝ := 1 - min |x| 1

theorem tent_iterate (n : ℕ) : tent^[2 * n] 0 = 0 ∧ tent^[2 * n + 1] 0 = 1 := by
  induction n with
  | zero => norm_num [tent]
  | succ n ih =>
    have e1 : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
    rw [e1]
    simp only [Function.iterate_succ_apply', ih.1]
    norm_num [tent]

theorem tent_no_limit (L : ℝ) : ¬ Tendsto (fun n => tent^[n] 0) atTop (𝓝 L) := by
  intro h
  have m2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop := tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
  have m3 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
  have hev := h.comp m2
  have hodd := h.comp m3
  have e0 : (fun n => tent^[n] 0) ∘ (fun n : ℕ => 2 * n) = fun _ => 0 := funext fun n => (tent_iterate n).1
  have e1 : (fun n => tent^[n] 0) ∘ (fun n : ℕ => 2 * n + 1) = fun _ => 1 := funext fun n => (tent_iterate n).2
  rw [e0] at hev
  rw [e1] at hodd
  have h0 : (0 : ℝ) = L := tendsto_nhds_unique tendsto_const_nhds hev
  have h1 : (1 : ℝ) = L := tendsto_nhds_unique tendsto_const_nhds hodd
  linarith

/-- A monotone map with a jump at `1`, the limit of its iterates from `0`. -/
noncomputable def jumpAt (x : ℝ) : ℝ := if x < 1 then (x + 1) / 2 else 2

theorem jumpAt_iterate (n : ℕ) : jumpAt^[n] 0 = 1 - (1 / 2) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hp : (0 : ℝ) < (1 / 2) ^ n := by positivity
    rw [jumpAt, ite_eq_left (by linarith : (1 : ℝ) - (1 / 2) ^ n < 1)]
    ring

theorem jumpAt_tendsto : Tendsto (fun n => jumpAt^[n] 0) atTop (𝓝 1) := by
  simp only [jumpAt_iterate]
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_sub (1 : ℝ)
  simpa using this

/-- **Every role of the discrete bootstrap is necessary.** -/
@[gaimua_req "GM-MCL-007"]
theorem discrete_necessary : AllNecessary discrete := by
  intro r
  match r with
  | ⟨0, _⟩ =>
    refine ⟨⟨tent, 0, 1⟩, fun r' hr => ?_, fun ⟨L, hL, _⟩ => tent_no_limit L hL⟩
    match r' with
    | ⟨0, _⟩ => exact absurd rfl hr
    | ⟨1, _⟩ => exact show d1 _ by norm_num [d1, tent]
    | ⟨2, _⟩ => exact show d2 _ from ⟨zero_le_one, fun x _ => by
        simp only [tent]; linarith [le_min (abs_nonneg x) zero_le_one]⟩
    | ⟨3, _⟩ => exact show d3 _ from continuous_const.sub (continuous_abs.min continuous_const)
  | ⟨1, _⟩ =>
    refine ⟨⟨fun x => x / 2, 1, 1⟩, fun r' hr => ?_, fun ⟨L, hL, _, h1, _⟩ => ?_⟩
    · match r' with
      | ⟨0, _⟩ => exact show d0 _ from fun a b h => by simp only; linarith
      | ⟨1, _⟩ => exact absurd rfl hr
      | ⟨2, _⟩ => exact show d2 _ from ⟨le_rfl, fun x hx => by simp only; linarith⟩
      | ⟨3, _⟩ => exact show d3 _ from continuous_id.div_const 2
    · have hz : Tendsto (fun n => (fun x : ℝ => x / 2)^[n] 1) atTop (𝓝 0) := by
        have e : (fun n => (fun x : ℝ => x / 2)^[n] 1) = fun n => (1 / 2 : ℝ) ^ n := by
          funext n
          induction n with
          | zero => norm_num
          | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ring
        rw [e]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have := tendsto_nhds_unique hL hz
      linarith
  | ⟨2, _⟩ =>
    refine ⟨⟨fun x => x + 1, 0, 0⟩, fun r' hr => ?_, fun ⟨L, _, hfix, _⟩ => by simp at hfix⟩
    match r' with
    | ⟨0, _⟩ => exact show d0 _ from fun a b h => by simp only; linarith
    | ⟨1, _⟩ => exact show d1 _ by norm_num [d1]
    | ⟨2, _⟩ => exact absurd rfl hr
    | ⟨3, _⟩ => exact show d3 _ from continuous_id.add continuous_const
  | ⟨3, _⟩ =>
    refine ⟨⟨jumpAt, 0, 2⟩, fun r' hr => ?_, fun ⟨L, hL, hfix, _⟩ => ?_⟩
    · match r' with
      | ⟨0, _⟩ =>
        refine show d0 _ from fun a b hab => ?_
        simp only [jumpAt]
        split_ifs with ha hb hb <;> linarith
      | ⟨1, _⟩ => exact show d1 _ by norm_num [d1, jumpAt]
      | ⟨2, _⟩ =>
        refine show d2 _ from ⟨by norm_num, fun x hx => ?_⟩
        simp only [jumpAt]
        split_ifs <;> linarith
      | ⟨3, _⟩ => exact absurd rfl hr
    · have h1 := tendsto_nhds_unique hL jumpAt_tendsto
      rw [h1] at hfix
      norm_num [jumpAt] at hfix

end GaiMua.Method.Bootstrap
