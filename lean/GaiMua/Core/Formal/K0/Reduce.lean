module

public import GaiMua.Core.Formal.K0.Checker

/-!
# AURORA-K0: registered reduction and bounded normalization (K0-META-004, -005)

The one-step reduction of [S01, Vol. III, §70.10.2]: registered alias unfolding and seven checker-internal
projections, reduced under projections. Projections are not public terms; they live in the internal language `IExpr`
(public expressions, levels, alias names, projections).

* **K0-META-004** (`subject_reduction`, `steps_preserve`): registered reduction preserves typing, for aliases and for
  every projection. An alias is typed as its registered target; each projection is typed from the sort of its
  argument.
* **K0-META-005** (`normalize_terminates`, `normalize_sound`): on an alias table admitted by a rank certificate
  (`certified`, the external structural acyclicity check of §70.10.2 made checkable), the bounded procedure of
  Fragment D5 with step bound at least `weight t + 1` never reports bound exhaustion or an alias cycle; whatever it
  returns as a normal form is reached by registered reduction and admits no further step. Bounded termination of the
  procedure is a property of the procedure (it is structurally recursive on its fuel and always stops);
  normalization of the calculus is the separate statement `strongly_normalizing`, which holds on certified tables
  because every step lowers `weight`.
* Fragment D5 (`defEqNf`): bound exhaustion, an alias cycle or a stuck projection give `unknown`, never inequality;
  `notEqual` is issued only for two distinct normal forms, and then the two terms have no common reduct
  (`notEqual_sound`).
-/

@[expose] public section

namespace GaiMua.K0

open Expr

inductive Proj where
  | worldLevel | speciesWorld | manifWorld | manifSpecies | transportSource | transportTarget | historySubject
  deriving DecidableEq, Repr

inductive IExpr where
  | base (e : Expr)
  | lvl (i : Nat)
  | alias (a : String)
  | proj (k : Proj) (t : IExpr)
  deriving DecidableEq, Repr

/-- An edition's alias table: alias name and registered target. -/
abbrev Table := List (String × IExpr)

/-- The projection rules of §70.10.2 on a constructor. -/
def headRed : Proj → Expr → Option IExpr
  | .worldLevel, world i _ => some (.lvl i)
  | .speciesWorld, species w _ => some (.base w)
  | .manifWorld, manif w _ _ _ _ => some (.base w)
  | .manifSpecies, manif _ s _ _ _ => some (.base s)
  | .transportSource, transport x _ _ => some (.base x)
  | .transportTarget, transport _ y _ => some (.base y)
  | .historySubject, histEmpty x => some (.base x)
  | _, _ => none

inductive Step (tbl : Table) : IExpr → IExpr → Prop
  | alias {a : String} {t : IExpr} : List.lookup a tbl = some t → Step tbl (.alias a) t
  | head {k : Proj} {e : Expr} {t : IExpr} : headRed k e = some t → Step tbl (.proj k (.base e)) t
  | cong {k : Proj} {t t' : IExpr} : Step tbl t t' → Step tbl (.proj k t) (.proj k t')

inductive Steps (tbl : Table) : IExpr → IExpr → Prop
  | refl {t : IExpr} : Steps tbl t t
  | step {t u v : IExpr} : Step tbl t u → Steps tbl u v → Steps tbl t v

inductive ITy where
  | ty (a : Expr)
  | level (i : Nat)
  deriving DecidableEq, Repr

variable (E : Edition) (tbl : Table) (Γ : Ctx)

/-- Typing of the internal language. -/
inductive IHasType : IExpr → ITy → Prop
  | base {e a : Expr} : HasType E Γ e a → IHasType (.base e) (.ty a)
  | lvl {i : Nat} : i < E.maxLevel → IHasType (.lvl i) (.level i)
  | alias {a : String} {t : IExpr} {T : ITy} : List.lookup a tbl = some t → IHasType t T → IHasType (.alias a) T
  | worldLevel {t : IExpr} {i : Nat} : IHasType t (.ty (worldS i)) → IHasType (.proj .worldLevel t) (.level i)
  | speciesWorld {t : IExpr} {w : Expr} {i : Nat} : IHasType t (.ty (speciesS w)) → HasType E Γ w (worldS i) →
      IHasType (.proj .speciesWorld t) (.ty (worldS i))
  | manifWorld {t : IExpr} {w s : Expr} {i : Nat} : IHasType t (.ty (manifS w s)) → HasType E Γ w (worldS i) →
      IHasType (.proj .manifWorld t) (.ty (worldS i))
  | manifSpecies {t : IExpr} {w s : Expr} : IHasType t (.ty (manifS w s)) →
      IHasType (.proj .manifSpecies t) (.ty (speciesS w))
  | transportSource {t : IExpr} {x y b : Expr} : IHasType t (.ty (transS x y)) → HasType E Γ x b →
      IHasType (.proj .transportSource t) (.ty b)
  | transportTarget {t : IExpr} {x y b : Expr} : IHasType t (.ty (transS x y)) → HasType E Γ y b →
      IHasType (.proj .transportTarget t) (.ty b)
  | historySubject {t : IExpr} {x b : Expr} : IHasType t (.ty (histS x)) → HasType E Γ x b →
      IHasType (.proj .historySubject t) (.ty b)

variable {E tbl Γ}

/-! ## K0-META-004 -/

/-- Registered reduction preserves typing, for alias unfolding and every projection. -/
@[gaimua_req "GM-FML-059" "GM-FML-063"]
theorem subject_reduction {t t' : IExpr} (hs : Step tbl t t') :
    ∀ {T : ITy}, IHasType E tbl Γ t T → IHasType E tbl Γ t' T := by
  induction hs with
  | alias hl =>
    intro T ht
    cases ht with
    | alias hl' ht' => rw [hl] at hl'; cases hl'; exact ht'
  | head hh =>
    rename_i k e _
    intro T ht
    cases k <;> cases e <;> simp [headRed] at hh <;> subst hh
    · cases ht with | worldLevel h => cases h with | base h => cases h with | world _ hi _ => exact .lvl hi
    · cases ht with | speciesWorld h hw => cases h with | base h => cases h; exact .base hw
    · cases ht with | manifWorld h hw => cases h with | base h => cases h; exact .base hw
    · cases ht with | manifSpecies h => cases h with | base h => cases h with | manif _ hs _ _ => exact .base hs
    · cases ht with | transportSource h hx => cases h with | base h => cases h; exact .base hx
    · cases ht with | transportTarget h hy => cases h with | base h => cases h; exact .base hy
    · cases ht with | historySubject h hx => cases h with | base h => cases h; exact .base hx
  | cong _ ih =>
    intro T ht
    cases ht with
    | worldLevel h => exact .worldLevel (ih h)
    | speciesWorld h hw => exact .speciesWorld (ih h) hw
    | manifWorld h hw => exact .manifWorld (ih h) hw
    | manifSpecies h => exact .manifSpecies (ih h)
    | transportSource h hx => exact .transportSource (ih h) hx
    | transportTarget h hy => exact .transportTarget (ih h) hy
    | historySubject h hx => exact .historySubject (ih h) hx

@[gaimua_req "GM-FML-063"]
theorem steps_preserve {t v : IExpr} (hs : Steps tbl t v) : ∀ {T : ITy}, IHasType E tbl Γ t T → IHasType E tbl Γ v T := by
  induction hs with
  | refl => exact id
  | step h _ ih => exact fun ht => ih (subject_reduction h ht)

/-! ## The deterministic step function -/

def step1 (tbl : Table) : IExpr → Option IExpr
  | .alias a => List.lookup a tbl
  | .proj k t => match step1 tbl t with
    | some t' => some (.proj k t')
    | none => match t with
      | .base e => headRed k e
      | _ => none
  | _ => none

theorem step1_sound : ∀ {t t' : IExpr}, step1 tbl t = some t' → Step tbl t t'
  | .alias _, _, h => .alias h
  | .base _, _, h => by simp [step1] at h
  | .lvl _, _, h => by simp [step1] at h
  | .proj k t, t', h => by
    simp only [step1] at h
    split at h
    · rename_i t'' h1; cases h; exact .cong (step1_sound h1)
    · split at h
      · exact .head h
      · cases h

theorem step1_complete {t t' : IExpr} (hs : Step tbl t t') : step1 tbl t = some t' := by
  induction hs with
  | alias h => simpa [step1] using h
  | head h => simpa [step1] using h
  | cong _ ih => simp [step1, ih]

theorem step_det {t a b : IExpr} (ha : Step tbl t a) (hb : Step tbl t b) : a = b := by
  have := (step1_complete ha).symm.trans (step1_complete hb)
  cases this; rfl

/-- `step1 t = none` exactly when `t` admits no registered step. -/
theorem step1_none_iff {t : IExpr} : step1 tbl t = none ↔ ∀ t', ¬ Step tbl t t' := by
  constructor
  · intro h t' hs; rw [step1_complete hs] at h; cases h
  · intro h
    cases hs : step1 tbl t with
    | none => rfl
    | some t' => exact absurd (step1_sound hs) (h t')

/-! ## Admission by a rank certificate, and the weight -/

def depth : IExpr → Nat
  | .proj _ t => depth t + 1
  | _ => 0

def leafAlias : IExpr → Option String
  | .alias a => some a
  | .proj _ t => leafAlias t
  | _ => none

/-- The termination measure: an alias weighs more than any registered target below its rank. -/
def weight (rank : String → Nat) (D : Nat) : IExpr → Nat
  | .base _ | .lvl _ => 0
  | .alias a => (rank a + 1) * D
  | .proj _ t => weight rank D t + 1

/-- Admission: every target is shallower than `D`, and a target ending in an alias names one of lower rank. -/
def certified (tbl : Table) (rank : String → Nat) (D : Nat) : Bool :=
  tbl.all fun (a, t) => decide (depth t < D) && match leafAlias t with
    | some b => decide (rank b < rank a)
    | none => true

theorem weight_eq (rank : String → Nat) (D : Nat) : ∀ t : IExpr,
    weight rank D t = depth t + (match leafAlias t with | some b => (rank b + 1) * D | none => 0)
  | .base _ | .lvl _ => by simp [weight, depth, leafAlias]
  | .alias a => by simp [weight, depth, leafAlias]
  | .proj _ t => by
    have := weight_eq rank D t
    simp only [weight, depth, leafAlias] at this ⊢
    omega

theorem lookup_mem : ∀ {tbl : Table} {a : String} {t : IExpr}, List.lookup a tbl = some t → (a, t) ∈ tbl
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: l, a, t, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk; cases h; rw [beq_iff_eq.mp hk]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-- Every registered step lowers the weight on a certified table. -/
theorem weight_decreases {rank : String → Nat} {D : Nat} (hc : certified tbl rank D = true) {t t' : IExpr}
    (hs : Step tbl t t') : weight rank D t' < weight rank D t := by
  induction hs with
  | alias hl =>
    rename_i a t
    have hm := List.all_eq_true.mp hc _ (lookup_mem hl)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨hd, hr⟩ := hm
    rw [weight_eq]
    simp only [weight]
    rw [Nat.add_mul, Nat.one_mul]
    split
    · rename_i b hb
      rw [hb] at hr
      simp only [decide_eq_true_eq] at hr
      have h1 : (rank b + 1) * D ≤ rank a * D := Nat.mul_le_mul_right D hr
      rw [Nat.add_mul, Nat.one_mul] at h1 ⊢
      omega
    · omega
  | head hh =>
    rename_i k e _
    cases k <;> cases e <;> simp [headRed] at hh <;> subst hh <;> simp [weight]
  | cong _ ih => simp only [weight]; omega

theorem steps_weight {rank : String → Nat} {D : Nat} (hc : certified tbl rank D = true) {t v : IExpr}
    (hs : Steps tbl t v) : weight rank D v ≤ weight rank D t := by
  induction hs with
  | refl => exact Nat.le_refl _
  | step h _ ih => exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (weight_decreases hc h))

/-- Normalization of the calculus on a certified table: there is no infinite chain of registered steps. -/
@[gaimua_req "GM-FML-063"]
theorem strongly_normalizing {rank : String → Nat} {D : Nat} (hc : certified tbl rank D = true) :
    WellFounded (fun u v : IExpr => Step tbl v u) :=
  Subrelation.wf (fun h => weight_decreases hc h) (measure (weight rank D)).wf

/-- A certified table has no alias cycle. -/
@[gaimua_req "GM-FML-063"]
theorem no_alias_cycle {rank : String → Nat} {D : Nat} (hc : certified tbl rank D = true) {a : String} {t : IExpr}
    (h1 : Step tbl (.alias a) t) (h2 : Steps tbl t (.alias a)) : False := by
  have := weight_decreases hc h1
  have := steps_weight hc h2
  omega

/-! ## The bounded procedure (Fragment D5) -/

inductive NfResult where
  | done (v : IExpr)
  | aliasCycle
  | unsupported
  | boundExceeded
  deriving DecidableEq, Repr

def isValue : IExpr → Bool
  | .base _ | .lvl _ => true
  | _ => false

/-- Normalization with a visited list and a step bound. -/
def nfAux (tbl : Table) : Nat → List IExpr → IExpr → NfResult
  | 0, _, _ => .boundExceeded
  | n + 1, seen, t =>
    if seen.contains t then .aliasCycle
    else match step1 tbl t with
      | some t' => nfAux tbl n (t :: seen) t'
      | none => if isValue t then .done t else .unsupported

def normalizeBounded (tbl : Table) (maxSteps : Nat) (t : IExpr) : NfResult := nfAux tbl maxSteps [] t

theorem nfAux_sound : ∀ (n : Nat) (seen : List IExpr) (t v : IExpr), nfAux tbl n seen t = .done v →
    Steps tbl t v ∧ (∀ v', ¬ Step tbl v v') ∧ isValue v = true
  | 0, _, _, _, h => by simp [nfAux] at h
  | n + 1, seen, t, v, h => by
    simp only [nfAux] at h
    split at h
    · cases h
    · split at h
      · rename_i t' hs
        obtain ⟨h1, h2, h3⟩ := nfAux_sound n _ _ _ h
        exact ⟨.step (step1_sound hs) h1, h2, h3⟩
      · rename_i hs
        split at h
        · rename_i hv; cases h; exact ⟨.refl, step1_none_iff.mp hs, hv⟩
        · cases h

/-- What the bounded procedure returns as a normal form is reached by registered reduction and is irreducible. -/
@[gaimua_req "GM-FML-063"]
theorem normalize_sound {n : Nat} {t v : IExpr} (h : normalizeBounded tbl n t = .done v) :
    Steps tbl t v ∧ (∀ v', ¬ Step tbl v v') ∧ isValue v = true :=
  nfAux_sound n [] t v h

/-- K0-META-004 for the procedure: the normal form keeps the type. -/
@[gaimua_req "GM-FML-063"]
theorem normalize_preserves {n : Nat} {t v : IExpr} {T : ITy} (h : normalizeBounded tbl n t = .done v)
    (ht : IHasType E tbl Γ t T) : IHasType E tbl Γ v T :=
  steps_preserve (normalize_sound h).1 ht

theorem nfAux_terminates {rank : String → Nat} {D : Nat} (hc : certified tbl rank D = true) :
    ∀ (n : Nat) (seen : List IExpr) (t : IExpr), weight rank D t < n → (∀ s ∈ seen, weight rank D t < weight rank D s) →
      nfAux tbl n seen t ≠ .boundExceeded ∧ nfAux tbl n seen t ≠ .aliasCycle
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, seen, t, hn, hs => by
    simp only [nfAux]
    split
    · rename_i hm
      have := hs t (List.contains_iff_mem.mp hm)
      omega
    · split
      · rename_i t' h1
        have hd := weight_decreases hc (step1_sound h1)
        refine nfAux_terminates hc n _ t' (by omega) ?_
        intro s hs'
        rcases List.mem_cons.mp hs' with rfl | hs'
        · exact hd
        · exact Nat.lt_trans hd (hs s hs')
      · split <;> simp

/-- K0-META-005: on a certified alias table, bounded normalization with step bound above the weight never reports
bound exhaustion or an alias cycle. -/
@[gaimua_req "GM-FML-063"]
theorem normalize_terminates {rank : String → Nat} {D : Nat} (hc : certified tbl rank D = true) {n : Nat} {t : IExpr}
    (hn : weight rank D t < n) :
    normalizeBounded tbl n t ≠ .boundExceeded ∧ normalizeBounded tbl n t ≠ .aliasCycle :=
  nfAux_terminates hc n [] t hn (by simp)

/-! ## Fragment D5: definitional equality by bounded normal forms -/

inductive EqOutcome where
  | accept
  | notEqual
  | unknown
  deriving DecidableEq, Repr

def defEqNf (tbl : Table) (n : Nat) (t u : IExpr) : EqOutcome :=
  match normalizeBounded tbl n t, normalizeBounded tbl n u with
  | .done v, .done w => if v == w then .accept else .notEqual
  | _, _ => .unknown

theorem steps_to_normal {t z v : IExpr} (hz : Steps tbl t z) (hv : Steps tbl t v) (hn : ∀ v', ¬ Step tbl v v') :
    Steps tbl z v := by
  induction hz generalizing v with
  | refl => exact hv
  | step h1 _ ih =>
    cases hv with
    | refl => exact absurd h1 (hn _)
    | step h2 r2 => rw [step_det h1 h2] at *; exact ih r2 hn

theorem normal_steps {v w : IExpr} (h : Steps tbl v w) (hn : ∀ v', ¬ Step tbl v v') : v = w := by
  cases h with
  | refl => rfl
  | step h1 _ => exact absurd h1 (hn _)

/-- An accepted definitional equality has a common reduct. -/
@[gaimua_req "GM-FML-059"]
theorem defEqNf_accept {n : Nat} {t u : IExpr} (h : defEqNf tbl n t u = .accept) :
    ∃ v, Steps tbl t v ∧ Steps tbl u v := by
  unfold defEqNf at h
  split at h
  · rename_i v w ht hu
    split at h
    · rename_i hvw
      rw [beq_iff_eq.mp hvw] at ht
      exact ⟨w, (normalize_sound ht).1, (normalize_sound hu).1⟩
    · cases h
  · cases h

/-- `notEqual` is issued only for two distinct normal forms, and then there is no common reduct. -/
@[gaimua_req "GM-FML-059"]
theorem notEqual_sound {n : Nat} {t u : IExpr} (h : defEqNf tbl n t u = .notEqual) :
    ¬ ∃ z, Steps tbl t z ∧ Steps tbl u z := by
  unfold defEqNf at h
  split at h
  · rename_i v w ht hu
    split at h
    · cases h
    · rename_i hvw
      rintro ⟨z, hz1, hz2⟩
      obtain ⟨hv1, hv2, _⟩ := normalize_sound ht
      obtain ⟨hw1, hw2, _⟩ := normalize_sound hu
      have hzv := steps_to_normal hz1 hv1 hv2
      have hzw := steps_to_normal hz2 hw1 hw2
      have e : v = w := normal_steps (steps_to_normal hzv hzw hw2) hv2
      subst e
      simp at hvw
  · cases h

/-! ## K0-META-015: a larger bound does not change a reached result -/

theorem nfAux_mono : ∀ (n m : Nat) (seen : List IExpr) (t : IExpr), n ≤ m → nfAux tbl n seen t ≠ .boundExceeded →
    nfAux tbl m seen t = nfAux tbl n seen t
  | 0, _, _, _, _, h => absurd (by simp [nfAux]) h
  | n + 1, 0, _, _, hnm, _ => absurd hnm (by omega)
  | n + 1, m + 1, seen, t, hnm, h => by
    simp only [nfAux] at h ⊢
    split
    · rfl
    · split
      · rename_i t' h1
        rw [h1] at h
        simp only [*] at h
        exact nfAux_mono n m _ _ (by omega) (by simpa [*] using h)
      · rfl

/-- K0-META-015 for Fragment D5: a definitional-equality outcome reached under a bound is unchanged under any
larger bound. -/
@[gaimua_req "GM-FML-063"]
theorem defEqNf_mono {n m : Nat} {t u : IExpr} (hnm : n ≤ m) (h : defEqNf tbl n t u ≠ .unknown) :
    defEqNf tbl m t u = defEqNf tbl n t u := by
  unfold defEqNf at h ⊢
  unfold normalizeBounded at h ⊢
  split at h
  · rename_i v w ht hu
    rw [nfAux_mono n m [] t hnm (by rw [ht]; simp), nfAux_mono n m [] u hnm (by rw [hu]; simp), ht, hu]
  · exact absurd rfl h

/-! ## Examples (§70.13.4, §70.14.7) -/

namespace Examples

def W : Expr := world 0 "L"

/-- An acyclic alias `a -> W`. -/
def tblA : Table := [("a", .base W)]

example : normalizeBounded tblA 4 (.alias "a") = .done (.base W) := by decide +kernel
example : normalizeBounded tblA 4 (.base W) = .done (.base W) := by decide +kernel
example : defEqNf tblA 4 (.alias "a") (.base W) = .accept := by decide +kernel
example : certified tblA (fun _ => 0) 1 = true := by decide +kernel
/-- A projection through an alias. -/
example : normalizeBounded tblA 4 (.proj .worldLevel (.alias "a")) = .done (.lvl 0) := by decide +kernel
/-- A stuck projection is `unsupported`, so equality is `unknown`. -/
example : normalizeBounded tblA 4 (.proj .historySubject (.alias "a")) = .unsupported := by decide +kernel

/-- Aliases `a -> b`, `b -> a`. -/
def tblC : Table := [("a", .alias "b"), ("b", .alias "a")]

example : normalizeBounded tblC 10 (.alias "a") = .aliasCycle := by decide +kernel
example : defEqNf tblC 10 (.alias "a") (.alias "b") = .unknown := by decide +kernel

/-- The cyclic table admits no rank certificate. -/
theorem tblC_not_certified (rank : String → Nat) (D : Nat) : certified tblC rank D = false := by
  simp only [certified, tblC, List.all_cons, List.all_nil, depth, leafAlias, Bool.and_true,
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

end Examples

end GaiMua.K0
