module

public import GaiMua.Core.Kernel.LinAlg

/-!
# Parameter optimisation and the exponent ledger (E2, E3; `[GM-MCL-010]`–`[GM-MCL-012]`)

A method's parameters — the length of a chain of lifts, the dimension of an auxiliary space, the order of a tensor
power — enter its cost as exponents, and the constraints between them are linear inequalities over ℚ in exponent
space: rows `aᵢ · x ≤ bᵢ`, one per step of the argument, and an objective `c · x` (the exponent of the bound) to be
made small. Ring R2 solves; ring R1 checks three kinds of certificate, each with its soundness theorem:

* a **point** `x` with every row satisfied (`feasible`);
* a **dual bound** `y ≥ 0` with `Σ yᵢ aᵢ = −c`: every feasible point has `c · x ≥ −y · b` (`lowerBound_sound`, weak
  duality); a point whose value equals that bound is optimal (`optimal_sound`);
* a **Farkas certificate** `y ≥ 0` with `Σ yᵢ aᵢ = 0` and `y · b < 0`: no point is feasible (`infeasible_sound`).

The **exponent ledger** records the parameters (name, form — exponent, power of a logarithm, constant — and source),
the rows with the step of the argument each encodes and the remedy registered for it, the objective and the target
exponent. `assess` decides: either the target is **reached** at a certified optimal choice of the parameters, or it
is behind a **barrier** — a certified bound above the target, located at the rows whose multipliers are positive
(the binding steps), of size `bound − target`, with the remedies of those steps (`[GM-MCL-012]`). A barrier is a
theorem that no choice of the parameters reaches the target in this model (`assess_barrier_sound`); it says nothing
about other models.
-/

@[expose] public section

namespace GaiMua.Method

open LinAlg

/-! ## Certificates and their soundness -/

/-- Componentwise `u ≤ v`, with equal lengths. -/
def leAll : Vec → Vec → Bool
  | a :: u, b :: v => decide (a ≤ b) && leAll u v
  | [], [] => true
  | _, _ => false

def shaped (A : Mat) (b c : Vec) : Bool := A.length == b.length && A.all (·.length == c.length)

def feasible (A : Mat) (b c x : Vec) : Bool := shaped A b c && x.length == c.length && leAll (mulVec A x) b

/-- A dual certificate: `y ≥ 0`, one multiplier per row, with `Σ yᵢ aᵢ + c = 0`. -/
def dualOk (A : Mat) (b c y : Vec) : Bool :=
  shaped A b c && y.length == A.length && y.all (fun w => decide (0 ≤ w)) && isZero (vadd (tmul A y c.length) c)

/-- A Farkas certificate of infeasibility: `y ≥ 0`, `Σ yᵢ aᵢ = 0`, `y · b < 0`. -/
def farkasOk (A : Mat) (b c y : Vec) : Bool :=
  shaped A b c && y.length == A.length && y.all (fun w => decide (0 ≤ w)) && isZero (tmul A y c.length) &&
    decide (dot y b < 0)

def lowerBound (b y : Vec) : Rat := -dot y b

theorem dot_le_of_leAll : ∀ (y u v : Vec), (∀ w ∈ y, 0 ≤ w) → y.length = u.length → leAll u v = true →
    dot y u ≤ dot y v
  | c :: y, a :: u, b :: v, hy, hl, h => by
    simp only [leAll, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [dot]
    have hc : 0 ≤ c := hy c (by simp)
    have ih := dot_le_of_leAll y u v (fun w hw => hy w (by simp [hw])) (by simpa using hl) h.2
    have : c * a ≤ c * b := Rat.mul_le_mul_of_nonneg_left h.1 hc
    grind
  | [], _, _, _, _, _ => by simp [dot]
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | _, _ :: _, [], _, _, h => by simp [leAll] at h

theorem length_mulVec (A : Mat) (x : Vec) : (mulVec A x).length = A.length := by simp [mulVec]

theorem shaped_rows (A : Mat) (b c : Vec) (h : shaped A b c = true) : ∀ r ∈ A, r.length = c.length := by
  intro r hr
  simp only [shaped, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  simpa using h.2 r hr

theorem dot_neg_of_isZero (u c x : Vec) (hu : u.length = x.length) (hc : c.length = x.length)
    (h : isZero (vadd u c) = true) : dot c x = -dot u x := by
  have h0 := dot_zero_of_isZero (vadd u c) x h
  rw [dot_vadd_left u c x hu hc] at h0
  grind

/-- **Weak duality.** A dual certificate bounds the objective below on every feasible point. -/
@[gaimua_req "GM-MCL-010"]
theorem lowerBound_sound (A : Mat) (b c y x : Vec) (hy : dualOk A b c y = true) (hx : feasible A b c x = true) :
    lowerBound b y ≤ dot c x := by
  simp only [dualOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hy
  obtain ⟨⟨⟨hs, hyl⟩, hy0⟩, hz⟩ := hy
  simp only [feasible, Bool.and_eq_true, beq_iff_eq] at hx
  obtain ⟨⟨_, hxl⟩, hle⟩ := hx
  have hrows := shaped_rows A b c hs
  have hrows' : ∀ r ∈ A, r.length = x.length := fun r hr => (hrows r hr).trans hxl.symm
  have htl : (tmul A y c.length).length = x.length := by rw [length_tmul A y _ hrows, hxl]
  have hneg := dot_neg_of_isZero (tmul A y c.length) c x htl hxl.symm hz
  have hdm := dot_mulVec A y x hrows' (by simp only [shaped, Bool.and_eq_true, beq_iff_eq] at hs; omega)
  rw [hxl] at hdm
  have hmono := dot_le_of_leAll y (mulVec A x) b hy0 (by rw [length_mulVec]; omega) hle
  simp only [lowerBound]
  rw [hneg, ← hdm]
  grind

/-- **Optimality.** A feasible point whose value equals a dual bound is optimal. -/
@[gaimua_req "GM-MCL-010"]
theorem optimal_sound (A : Mat) (b c x y : Vec) (_hx : feasible A b c x = true) (hy : dualOk A b c y = true)
    (heq : dot c x = lowerBound b y) : ∀ x', feasible A b c x' = true → dot c x ≤ dot c x' := by
  intro x' hx'
  rw [heq]
  exact lowerBound_sound A b c y x' hy hx'

/-- **Farkas.** A Farkas certificate excludes every point. -/
@[gaimua_req "GM-MCL-010"]
theorem infeasible_sound (A : Mat) (b c y : Vec) (hy : farkasOk A b c y = true) :
    ∀ x, feasible A b c x = false ∨ ¬ feasible A b c x = true := by
  intro x
  right
  intro hx
  simp only [farkasOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hy
  obtain ⟨⟨⟨⟨hs, hyl⟩, hy0⟩, hz⟩, hneg⟩ := hy
  simp only [feasible, Bool.and_eq_true, beq_iff_eq] at hx
  obtain ⟨⟨_, hxl⟩, hle⟩ := hx
  have hrows := shaped_rows A b c hs
  have hrows' : ∀ r ∈ A, r.length = x.length := fun r hr => (hrows r hr).trans hxl.symm
  have hdm := dot_mulVec A y x hrows' (by simp only [shaped, Bool.and_eq_true, beq_iff_eq] at hs; omega)
  rw [hxl] at hdm
  have h0 := dot_zero_of_isZero (tmul A y c.length) x hz
  have hmono := dot_le_of_leAll y (mulVec A x) b hy0 (by rw [length_mulVec]; omega) hle
  grind

/-! ## The exponent ledger -/

/-- A parameter of the ledger: name, form (`exponent`, `log-power`, `constant`) and source. -/
structure Param where
  name : String
  form : String
  source : String
  deriving Repr

/-- A row of the ledger: the step of the argument it encodes, its coefficients, its bound, and the remedy registered
for the step (an extension the planner may propose when the step binds). -/
structure Row where
  step : String
  coeffs : Vec
  bound : Rat
  remedy : String
  deriving Repr

structure Ledger where
  params : List Param
  rows : List Row
  objective : Vec
  target : Rat
  deriving Repr

def Ledger.A (L : Ledger) : Mat := L.rows.map (·.coeffs)
def Ledger.b (L : Ledger) : Vec := L.rows.map (·.bound)

def Param.ok (p : Param) : Bool := !p.name.isEmpty && !p.source.isEmpty && ["exponent", "log-power", "constant"].contains p.form

/-- The ledger is well formed: a parameter per coordinate, each with its form and source; every row names its step. -/
def Ledger.ok (L : Ledger) : Bool :=
  L.params.length == L.objective.length && L.params.all Param.ok && L.rows.all (fun r => !r.step.isEmpty) &&
    shaped L.A L.b L.objective

/-- The verdict of the ledger. -/
inductive Verdict where
  /-- the target is reached at a certified optimal parameter choice `x`, of value `value` -/
  | reached (x : Vec) (value : Rat)
  /-- the target is behind a barrier: no feasible choice is below `bound`; located at `steps`, of size `gap` -/
  | barrier (bound gap : Rat) (steps remedies : List String)
  deriving Repr, DecidableEq

instance : DecidableEq (Except (String × String) Verdict) := fun a b =>
  match a, b with
  | .ok x, .ok y => if h : x = y then isTrue (h ▸ rfl) else isFalse fun e => h (by cases e; rfl)
  | .error x, .error y => if h : x = y then isTrue (h ▸ rfl) else isFalse fun e => h (by cases e; rfl)
  | .ok _, .error _ => isFalse fun e => by cases e
  | .error _, .ok _ => isFalse fun e => by cases e

/-- The steps (and remedies) whose multipliers are positive: where the argument binds. -/
def binding (L : Ledger) (y : Vec) : List Row := (L.rows.zip y).filterMap fun (r, w) => if 0 < w then some r else none

/-- Decide the ledger from the certificates of ring R2 (`[GM-MCL-011]`, `[GM-MCL-012]`). -/
def assess (L : Ledger) (x y : Vec) : Except (String × String) Verdict :=
  if !L.ok then .error ("F-MCL-LEDGER-ENTRY-MALFORMED", "a parameter lacks its form or source, or a row its step")
  else if !dualOk L.A L.b L.objective y then
    .error ("F-MCL-LP-CERTIFICATE-INVALID", "the multipliers are not a dual certificate of the ledger")
  else if L.target < lowerBound L.b y then
    let bd := lowerBound L.b y
    let bs := binding L y
    .ok (.barrier bd (bd - L.target) (bs.map (·.step)) (bs.map (·.remedy)))
  else if feasible L.A L.b L.objective x && dot L.objective x == lowerBound L.b y && dot L.objective x ≤ L.target then
    .ok (.reached x (dot L.objective x))
  else .error ("F-MCL-LP-CERTIFICATE-INVALID", "the point is not feasible, or not optimal for the multipliers")

/-- **A reached target is reached at a certified optimum.** -/
@[gaimua_req "GM-MCL-011"]
theorem assess_reached_sound (L : Ledger) (x y x0 : Vec) (v : Rat) (h : assess L x y = .ok (.reached x0 v)) :
    x0 = x ∧ feasible L.A L.b L.objective x = true ∧ dot L.objective x ≤ L.target ∧
      ∀ x', feasible L.A L.b L.objective x' = true → dot L.objective x ≤ dot L.objective x' := by
  unfold assess at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hd
      split at h
      · cases h
      · split at h
        · rename_i hc
          simp only [Except.ok.injEq, Verdict.reached.injEq] at h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          refine ⟨h.1.symm, hc.1.1, hc.2, ?_⟩
          exact optimal_sound L.A L.b L.objective x y hc.1.1 (by simpa using hd) hc.1.2
        · cases h

/-- **A barrier is a theorem: no feasible choice of the parameters reaches the target.** -/
@[gaimua_req "GM-MCL-012"]
theorem assess_barrier_sound (L : Ledger) (x y : Vec) (bd gap : Rat) (st rm : List String)
    (h : assess L x y = .ok (.barrier bd gap st rm)) :
    ∀ x', feasible L.A L.b L.objective x' = true → L.target < dot L.objective x' := by
  intro x' hx'
  unfold assess at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hd
      split at h
      · rename_i ht
        have := lowerBound_sound L.A L.b L.objective y x' (by simpa using hd) hx'
        grind
      · split at h <;> cases h

end GaiMua.Method
