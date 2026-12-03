module

public import GaiMua.Core.Kernel.LinAlg
public import GaiMua.Core.Math.Finite

/-!
# Chapter 31: L3, the nucleus activation, exactly over ℚ

The closed nucleus at a threshold field `θ` acts stalkwise as `x ↦ max(x, θ)` (`[GM-TOP-044]`).

* `close_idem`: it is idempotent, so the idempotence defect of the closed nucleus is exactly zero.
* `close_comp`: a modality schedule — a chain of threshold fields — composes to the closed nucleus at the join of
  the thresholds (`[GM-TOP-051]`); the composite is formed that way and a pointwise join of arbitrary nuclei is
  refused.
* `poolStride1`: stride-one max pooling is not idempotent, and the window composition that refutes it is returned
  (`[GM-TOP-050]`).
* `rowMonomial` (`[GM-TOP-055]`): a coordinatewise activation is natural for a sheaf only when each restriction is
  a non-negative row-monomial matrix; the check is exact and the offending row is reported.
* The layer changes the section channel only; the index and certificate channels are returned byte-identical
  (`layer_channels`, `[GM-TOP-044]`).
-/

@[expose] public section

namespace GaiMua.Nucleus

open LinAlg Finite

def rmax (a b : Rat) : Rat := if a ≤ b then b else a

theorem rmax_idem (a t : Rat) : rmax (rmax a t) t = rmax a t := by
  unfold rmax
  by_cases h : a ≤ t <;> simp [h]

theorem rmax_assoc (a s t : Rat) : rmax (rmax a s) t = rmax a (rmax s t) := by
  unfold rmax
  by_cases h1 : a ≤ s <;> by_cases h2 : s ≤ t <;> by_cases h3 : a ≤ t <;> simp_all <;> grind

/-- The closed nucleus at the threshold field `θ`. -/
def close (θ x : Vec) : Vec := List.zipWith rmax x θ

/-- **Idempotence.** The closed nucleus is idempotent: its idempotence defect is exactly zero. -/
@[gaimua_req "GM-TOP-044" "GM-TOP-045"]
theorem close_idem : ∀ (θ x : Vec), close θ (close θ x) = close θ x
  | t :: θ, a :: x => by simp only [close, List.zipWith_cons_cons, rmax_idem]; exact congrArg _ (close_idem θ x)
  | [], _ => by simp [close]
  | _ :: _, [] => by simp [close]

def vjoin (s t : Vec) : Vec := List.zipWith rmax s t

/-- **The schedule composes to the nucleus at the join.** Applying the threshold `s` and then `t` is the closed
nucleus at `s ∨ t`. -/
@[gaimua_req "GM-TOP-051"]
theorem close_comp : ∀ (s t x : Vec), x.length = s.length → s.length = t.length →
    close t (close s x) = close (vjoin s t) x
  | a :: s, b :: t, c :: x, h1, h2 => by
    simp only [close, vjoin, List.zipWith_cons_cons, rmax_assoc]
    exact congrArg _ (close_comp s t x (by simpa using h1) (by simpa using h2))
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, _, h2 => by simp at h2
  | _ :: _, [], _, _, h2 => by simp at h2
  | [], [], _ :: _, h1, _ => by simp at h1
  | _ :: _, _ :: _, [], h1, _ => by simp at h1

/-- `[GM-TOP-051]`: the composite of a schedule, as the nucleus at the join of its thresholds. -/
@[gaimua_req "GM-TOP-051"]
def schedule (n : Nat) (thresholds : List Vec) : R Vec := do
  need (thresholds.all (·.length == n)) "F-NUC-JOIN-POINTWISE" "every threshold field has the stalk dimension"
  match thresholds with
  | [] => throw ("F-NUC-JOIN-POINTWISE", "a schedule has at least one threshold field")
  | t :: rest => pure (rest.foldl vjoin t)

/-! ## Stride-one pooling -/

/-- Stride-one max pooling with a window of two, the last coordinate kept. -/
def poolStride1 : Vec → Vec
  | a :: b :: rest => rmax a b :: poolStride1 (b :: rest)
  | l => l

/-- `[GM-TOP-050]`: a witness that stride-one pooling is not idempotent: a vector `x` with `pool (pool x) ≠ pool x`. -/
@[gaimua_req "GM-TOP-050"]
theorem pool_not_idempotent : poolStride1 (poolStride1 [0, 0, 1]) ≠ poolStride1 [0, 0, 1] := by
  decide

/-! ## Naturality of a coordinatewise activation -/

/-- `[GM-TOP-055]`: the first row of the restriction that is not non-negative monomial. -/
@[gaimua_req "GM-TOP-055"]
def rowMonomial (F : Mat) : Option Nat :=
  (List.range F.length).find? fun i =>
    let r := F.getD i []
    !(r.all (0 ≤ ·)) || (r.filter (· != 0)).length > 1

/-- A non-negative monomial entry commutes with the coordinatewise maximum: `c · max(x, t) = max(c x, c t)`, the
row-by-row content of naturality for a non-negative row-monomial restriction. -/
@[gaimua_req "GM-TOP-055"]
theorem monomial_row_natural (c t x : Rat) (hc : 0 ≤ c) : c * rmax x t = rmax (c * x) (c * t) := by
  unfold rmax
  by_cases h : x ≤ t
  · have : c * x ≤ c * t := Rat.mul_le_mul_of_nonneg_left h hc
    simp [h, this]
  · have h' : t ≤ x := by
      rcases (Rat.le_total : x ≤ t ∨ t ≤ x) with e | e
      · exact absurd e h
      · exact e
    have hle : c * t ≤ c * x := Rat.mul_le_mul_of_nonneg_left h' hc
    by_cases h2 : c * x ≤ c * t
    · have : c * x = c * t := Rat.le_antisymm h2 hle
      simp [h, this]
    · simp [h, h2]

/-! ## The three channels -/

structure State where
  index : List Nat
  sections : Vec
  certificate : List Nat

def layer (θ : Vec) (s : State) : State := { s with sections := close θ s.sections }

/-- `[GM-TOP-044]`: the layer changes the sections and leaves the index and certificate channels untouched. -/
@[gaimua_req "GM-TOP-044"]
theorem layer_channels (θ : Vec) (s : State) :
    (layer θ s).index = s.index ∧ (layer θ s).certificate = s.certificate := ⟨rfl, rfl⟩

end GaiMua.Nucleus
