module

public import GaiMua.Core.Kernel.LinAlg
public import GaiMua.Core.Math.Finite
public import GaiMua.Core.Math.Descent

/-!
# The decision gates of Chapters 32 and 36, exactly over ℚ

**The answer gate and the reconstruction gate (§32.9).** The answer, report and abstain decision reads the
normalised right residual alone (`[GM-TOP-086]`; `verdict_blind_to_left`). An output that consumes the reconstruction
is gated in addition on the left residual and is suppressed, in favour of the harmonic and blame information, where
that gate fails (`[GM-TOP-087]`; `reconstruction_gated`).

**Statistics (`[GM-TOP-082]`).** A sample enters a reported statistic only with its solve report, and only when the
solve converged to its declared tolerance; every other sample is excluded with its cause (`statistic_converged`).

**The descent gate (§36.5).** The gate tests the degree-zero condition `‖δ⁰ s‖ ≤ ε` (squared, exactly) and never a
first-cohomology quantity (`[GM-TOP-171]`). The gated group's baseline is taken over the whole group before masking,
outside the gate (`[GM-TOP-172]`; `baseline_outside_gate`), and the report records that a globally consistent false
rollout is not masked at any threshold (`global_never_masked`, S02 Theorem 62.10 (b)).
-/

@[expose] public section

namespace GaiMua.Readout

open LinAlg Finite

/-! ## Chapter 32: the two gates -/

inductive Verdict where
  | answerDirectly | conflictReport | abstain
  deriving DecidableEq, Repr

/-- The answer gate on the normalised squared right residual `r` and thresholds `t₁ ≤ t₂`. -/
def verdict (r t1 t2 : Rat) : Verdict :=
  if r ≤ t1 * t1 then .answerDirectly else if r ≤ t2 * t2 then .conflictReport else .abstain

structure Decision where
  verdict : Verdict
  /-- whether the reconstruction may be released -/
  released : Bool

/-- `[GM-TOP-086]`, `[GM-TOP-087]`: the decision on the right residual `r` and the squared left residual `l`. -/
@[gaimua_req "GM-TOP-086" "GM-TOP-087"]
def decision (r l t1 t2 lt : Rat) : Decision := ⟨verdict r t1 t2, l ≤ lt * lt⟩

/-- **The answer gate is blind to the left residual.** -/
@[gaimua_req "GM-TOP-086"]
theorem verdict_blind_to_left (r l l' t1 t2 lt lt' : Rat) :
    (decision r l t1 t2 lt).verdict = (decision r l' t1 t2 lt').verdict := rfl

/-- **The reconstruction is released only through the left gate.** -/
@[gaimua_req "GM-TOP-087"]
theorem reconstruction_gated (r l t1 t2 lt : Rat) (h : (decision r l t1 t2 lt).released = true) : l ≤ lt * lt := by
  simpa [decision] using h

/-- `[GM-TOP-083]`: the two-sided part of an obstruction certificate, populated from what the checker accepted: both
residuals, both witnesses, and the categorical status recorded as open. -/
@[gaimua_req "GM-TOP-083"]
def twoSided (right normalised total left : Rat) (kernel : List Vec) (cokernel : Vec) : List (String × Json) :=
  [("right_residual", .obj [("squared", Descent.ratJ right), ("normalised_squared", Descent.ratJ normalised),
      ("datum_norm_squared", Descent.ratJ total)]),
   ("left_residual", .obj [("squared", Descent.ratJ left)]),
   ("kernel_witness", .arr (kernel.map fun v => .arr (v.map Descent.ratJ))),
   ("cokernel_witness", .arr (cokernel.map Descent.ratJ)),
   ("categorical_status", .str "Open")]

/-- **Every field is populated, and the categorical status is open.** -/
@[gaimua_req "GM-TOP-083"]
theorem twoSided_populated (right normalised total left : Rat) (kernel : List Vec) (cokernel : Vec) :
    (twoSided right normalised total left kernel cokernel).map (·.1) =
      ["right_residual", "left_residual", "kernel_witness", "cokernel_witness", "categorical_status"] ∧
    (twoSided right normalised total left kernel cokernel).lookup "categorical_status" = some (.str "Open") :=
  ⟨rfl, rfl⟩

/-- One sample of a statistic: its residual, and its solve report if it has one (converged, final residual,
declared tolerance). -/
structure Sample where
  residual : Rat
  report : Option (Bool × Rat × Rat)

/-- Whether a sample may enter a statistic, and the cause when it may not. -/
def countable (s : Sample) : Except String Rat :=
  match s.report with
  | none => .error "the residual has no solve report"
  | some (conv, final, tol) =>
    if conv && final ≤ tol then .ok s.residual else .error "the solve did not converge to its declared tolerance"

/-- `[GM-TOP-082]`: the included residuals, and the excluded samples with their causes. -/
@[gaimua_req "GM-TOP-082"]
def statistic (ss : List Sample) : List Rat × List (Nat × String) :=
  ss.zipIdx.foldr (fun (s, i) (inc, exc) => match countable s with
    | .ok r => (r :: inc, exc)
    | .error c => (inc, (i, c) :: exc)) ([], [])

/-- **Only converged samples with a solve report are counted.** -/
@[gaimua_req "GM-TOP-082"]
theorem statistic_converged (ss : List Sample) (r : Rat) (h : r ∈ (statistic ss).1) :
    ∃ s ∈ ss, ∃ final tol, s.report = some (true, final, tol) ∧ final ≤ tol ∧ s.residual = r := by
  unfold statistic at h
  suffices H : ∀ (l : List (Sample × Nat)), r ∈ (l.foldr (fun (s, i) (inc, exc) => match countable s with
      | .ok r => (r :: inc, exc)
      | .error c => (inc, (i, c) :: exc)) (([] : List Rat), ([] : List (Nat × String)))).1 →
      ∃ p ∈ l, ∃ final tol, p.1.report = some (true, final, tol) ∧ final ≤ tol ∧ p.1.residual = r by
    obtain ⟨⟨s, i⟩, hp, rest⟩ := H _ h
    exact ⟨s, List.fst_mem_of_mem_zipIdx hp, rest⟩
  intro l
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨s, i⟩ := p
    intro hm
    simp only [List.foldr_cons] at hm
    split at hm
    · rename_i r' ha
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · refine ⟨(s, i), by simp, ?_⟩
        unfold countable at ha
        split at ha
        · cases ha
        · rename_i conv final tol hr
          split at ha
          · rename_i hct
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hct
            obtain ⟨hc, ht⟩ := hct
            cases ha
            exact ⟨final, tol, by rw [hr, hc], ht, rfl⟩
          · cases ha
      · obtain ⟨q, hq, rest⟩ := ih hm
        exact ⟨q, by simp [hq], rest⟩
    · obtain ⟨q, hq, rest⟩ := ih hm
      exact ⟨q, by simp [hq], rest⟩

/-! ## Chapter 36: the descent gate -/

/-- The squared obstruction index of a rollout's sections, `‖δ⁰ s‖²`. -/
def oiSq (δ : Mat) (s : Vec) : Rat := normSq (mulVec δ s)

/-- The gate at tolerance `ε ≥ 0`: the rollout survives when `‖δ⁰ s‖² ≤ ε²`. -/
def survives (δ : Mat) (ε : Rat) (s : Vec) : Bool := oiSq δ s ≤ ε * ε

/-- `[GM-TOP-171]`: the gate tests the degree-zero condition; a first-cohomology quantity is refused. -/
@[gaimua_req "GM-TOP-171"]
def gateCondition (condition : String) : R Unit :=
  need (condition == "DegreeZeroCocycle") "F-ADV-GATE-ON-H1"
    "a rollout's local sections glue exactly when their coboundary vanishes, a degree-zero condition; the first cohomology answers a different question"

/-- **No global hack is masked** (S02, Theorem 62.10 (b)): a rollout whose sections glue survives at every threshold. -/
@[gaimua_req "GM-TOP-172"]
theorem global_never_masked (δ : Mat) (s : Vec) (ε : Rat) (h : isZero (mulVec δ s) = true) :
    survives δ ε s = true := by
  have hz : oiSq δ s = 0 := by
    unfold oiSq normSq
    exact dot_zero_of_isZero _ _ h
  simp only [survives, hz, decide_eq_true_eq]
  exact sq_nonneg ε

/-- The corrected baseline (S02, Proposition 62.11 (i)): the group mean of the rewards, formed before masking. -/
def baseline (rewards : Vec) : Rat := if rewards.isEmpty then 0 else rewards.sum / rewards.length

/-- The gated advantages `g_i R_i − b`, the baseline outside the gate. -/
def advantages (rewards : Vec) (gates : List Bool) : Vec :=
  List.zipWith (fun r g => (if g then r else 0) - baseline rewards) rewards gates

/-- **The baseline is outside the gate**: the advantage of rollout `i` is its gated reward minus one constant of the
group, the same whichever rollouts the gate masks. -/
@[gaimua_req "GM-TOP-172"]
theorem advantage_outside_gate (rewards : Vec) (g : List Bool) (i : Nat) (h1 : i < rewards.length)
    (h2 : i < g.length) :
    (advantages rewards g)[i]'(by simp [advantages]; omega) =
      (if g[i] then rewards[i] else 0) - baseline rewards := by
  simp [advantages]

/-- `[GM-TOP-172]`: the baseline of a gated group is the corrected one. -/
@[gaimua_req "GM-TOP-172"]
def baselineMode (mode : String) : R Unit :=
  need (mode == "GroupBeforeMasking") "F-ADV-BASELINE-UNCORRECTED"
    "a baseline formed from the survivors, or multiplied by the gate, is not an unbiased estimator of the gated return; the group is centred before masking"

/-- The variance inflation of the survivors' leave-one-out baseline, `(G − 1)/(M − 1)`, defined for `M ≥ 2`. -/
def inflation (g m : Nat) : Option Rat := if m ≥ 2 then some (((g : Rat) - 1) / ((m : Rat) - 1)) else none

end GaiMua.Readout
