module

public import GaiMua.Core.Method.Registry

/-!
# Bootstrap across rounds of discovery (E9; `[GM-MCL-018]`, `[GM-MCL-019]`)

A round has a budget fixed at its start and a registry of stand-ins. Each attempt of the round costs part of the
budget and ends one of two ways: **certified** — the kernel accepted a statement, and its proof becomes a registry
entry for a role in a world, usable from then on — or **refused** — the failure is kept as a typed residual record.
The next round starts from the registry and the residuals of the previous one, with a new budget of its own.

Proved here, on every step and on every run of steps (`run`):
* the budget of a round never changes and what is spent only grows, never beyond the budget (`step_budget`);
* every refusal is carried forward as a residual (`step_carries_failure`), and no residual is lost (`run_residuals`);
* an entry enters the registry only through admission: a certified attempt with a kernel receipt and an entry well
  formed against the library (`step_admission`, `run_admission`), and no entry is removed (`run_registry_grows`).

These are the invariants the method calculus needs of the discovery loop; the loop of Chapter 73 as a whole is M4.
-/

@[expose] public section

namespace GaiMua.Method

inductive AttemptResult where
  /-- the kernel accepted the statement; `receipt` is its statement digest; `entry` registers the proof as a stand-in -/
  | certified (receipt : String) (entry : Entry)
  /-- the attempt failed; `residual` is the typed record of the failure -/
  | refused (code : String) (residual : String)
  deriving Repr

structure Attempt where
  label : String
  cost : Nat
  result : AttemptResult
  deriving Repr

structure RoundState where
  round : Nat
  budget : Nat
  spent : Nat
  registry : List Entry
  residuals : List String
  deriving Repr

abbrev RResult := Except (String × String)

/-- Admission of a certified result: a receipt and a well-formed entry. -/
def admits (lib : List SkeletonDecl) (receipt : String) (e : Entry) : Bool := !receipt.isEmpty && entryOk lib e

def step (lib : List SkeletonDecl) (s : RoundState) (a : Attempt) : RResult RoundState :=
  if s.budget < s.spent + a.cost then
    .error ("F-MCL-ROUND-BUDGET-EXCEEDED", s!"{a.label}: the round's budget {s.budget} is exhausted")
  else match a.result with
    | .certified receipt e =>
      if admits lib receipt e then .ok { s with spent := s.spent + a.cost, registry := s.registry ++ [e] }
      else .error ("F-MCL-ADMISSION-REFUSED", s!"{a.label}: a certified result enters only with a receipt and a well-formed entry")
    | .refused _ residual =>
      if residual.isEmpty then .error ("F-MCL-RESIDUAL-DROPPED", s!"{a.label}: a refusal must leave a residual")
      else .ok { s with spent := s.spent + a.cost, residuals := s.residuals ++ [residual] }

/-- The next round: same registry and residuals, a new budget, nothing spent. -/
def nextRound (s : RoundState) (budget : Nat) : RoundState := { s with round := s.round + 1, budget, spent := 0 }

/-- **The budget of a round is fixed; what is spent only grows, within it** (`[GM-MCL-018]`). -/
@[gaimua_req "GM-MCL-018"]
theorem step_budget (lib : List SkeletonDecl) (s s' : RoundState) (a : Attempt) (h : step lib s a = .ok s') :
    s'.budget = s.budget ∧ s.spent ≤ s'.spent ∧ s'.spent ≤ s'.budget ∧ s'.round = s.round := by
  unfold step at h
  by_cases hb : s.budget < s.spent + a.cost
  · simp only [hb, ite_true, reduceCtorEq] at h
  · simp only [hb, ite_false] at h
    have hle : s.spent + a.cost ≤ s.budget := by omega
    revert h
    cases a.result with
    | certified rc e =>
      intro h
      simp only at h
      by_cases ha : admits lib rc e = true
      · simp only [ha, ite_true, Except.ok.injEq] at h
        subst h
        exact ⟨rfl, Nat.le_add_right _ _, hle, rfl⟩
      · simp only [ha, Bool.false_eq_true, ite_false, reduceCtorEq] at h
    | refused c r =>
      intro h
      simp only at h
      by_cases hr : r.isEmpty = true
      · simp only [hr, ite_true, reduceCtorEq] at h
      · simp only [hr, Bool.false_eq_true, ite_false, Except.ok.injEq] at h
        subst h
        exact ⟨rfl, Nat.le_add_right _ _, hle, rfl⟩

/-- **Every refusal is carried as a residual** (`[GM-MCL-018]`). -/
@[gaimua_req "GM-MCL-018"]
theorem step_carries_failure (lib : List SkeletonDecl) (s s' : RoundState) (a : Attempt) (code r : String)
    (ha : a.result = .refused code r) (h : step lib s a = .ok s') : s'.residuals = s.residuals ++ [r] ∧ r ≠ "" := by
  unfold step at h
  split at h
  · cases h
  · rw [ha] at h
    simp only at h
    split at h
    · cases h
    · rename_i hr
      cases h
      exact ⟨rfl, by simpa [String.isEmpty] using hr⟩

/-- **An entry enters only through admission** (`[GM-MCL-019]`). -/
@[gaimua_req "GM-MCL-019"]
theorem step_admission (lib : List SkeletonDecl) (s s' : RoundState) (a : Attempt) (h : step lib s a = .ok s') :
    (s'.registry = s.registry ∨ ∃ rc e, a.result = .certified rc e ∧ admits lib rc e = true ∧ s'.registry = s.registry ++ [e]) ∧
      ∃ extra, s'.residuals = s.residuals ++ extra := by
  unfold step at h
  split at h
  · cases h
  · revert h
    cases hr : a.result with
    | certified rc e =>
      intro h
      simp only at h
      split at h
      · rename_i hadm
        cases h
        exact ⟨Or.inr ⟨rc, e, rfl, hadm, rfl⟩, [], by simp⟩
      · cases h
    | refused c r =>
      intro h
      simp only at h
      split at h
      · cases h
      · cases h
        exact ⟨Or.inl rfl, [r], rfl⟩

/-- A run of attempts within one round. -/
def run (lib : List SkeletonDecl) : RoundState → List Attempt → RResult RoundState
  | s, [] => .ok s
  | s, a :: as => match step lib s a with
    | .ok s' => run lib s' as
    | .error e => .error e

/-- **The registry only grows, and only by admitted entries; no residual is lost** (`[GM-MCL-019]`). -/
@[gaimua_req "GM-MCL-018" "GM-MCL-019"]
theorem run_admission (lib : List SkeletonDecl) : ∀ (as : List Attempt) (s s' : RoundState), run lib s as = .ok s' →
    (∃ new, s'.registry = s.registry ++ new ∧ ∀ e ∈ new, ∃ a ∈ as, ∃ rc, a.result = .certified rc e ∧ admits lib rc e = true) ∧
      (∃ extra, s'.residuals = s.residuals ++ extra) ∧ s'.budget = s.budget ∧ s'.spent ≤ s'.budget ∨ as = [] := by
  intro as
  induction as with
  | nil => intro s s' _; exact Or.inr rfl
  | cons a as ih =>
    intro s s' h
    left
    simp only [run] at h
    split at h
    · rename_i s1 h1
      obtain ⟨hreg, ⟨ex1, hres⟩⟩ := step_admission lib s s1 a h1
      obtain ⟨hb1, _, hsp1, _⟩ := step_budget lib s s1 a h1
      rcases ih s1 s' h with ⟨⟨new, hn, hnew⟩, ⟨ex2, hres2⟩, hb2, hsp2⟩ | hnil
      · refine ⟨?_, ⟨ex1 ++ ex2, by rw [hres2, hres, List.append_assoc]⟩, hb2.trans hb1, hsp2⟩
        rcases hreg with hr | ⟨rc, e, hae, hadm, hr⟩
        · exact ⟨new, by rw [hn, hr], fun e he => by
            obtain ⟨a', ha', rc', h'⟩ := hnew e he
            exact ⟨a', List.mem_cons_of_mem _ ha', rc', h'⟩⟩
        · refine ⟨e :: new, by rw [hn, hr, List.append_assoc]; rfl, fun e' he' => ?_⟩
          rcases List.mem_cons.1 he' with rfl | he'
          · exact ⟨a, List.mem_cons_self, rc, hae, hadm⟩
          · obtain ⟨a', ha', rc', h'⟩ := hnew e' he'
            exact ⟨a', List.mem_cons_of_mem _ ha', rc', h'⟩
      · subst hnil
        simp only [run] at h
        cases h
        refine ⟨?_, ⟨ex1, hres⟩, hb1, hsp1⟩
        rcases hreg with hr | ⟨rc, e, hae, hadm, hr⟩
        · exact ⟨[], by rw [hr]; simp, fun e he => by simp at he⟩
        · exact ⟨[e], hr, fun e' he' => by
            simp only [List.mem_singleton] at he'
            subst he'
            exact ⟨a, List.mem_cons_self, rc, hae, hadm⟩⟩
    · cases h

/-- The next round keeps the registry and the residuals. -/
@[gaimua_req "GM-MCL-019"]
theorem nextRound_keeps (s : RoundState) (b : Nat) :
    (nextRound s b).registry = s.registry ∧ (nextRound s b).residuals = s.residuals ∧ (nextRound s b).spent = 0 :=
  ⟨rfl, rfl, rfl⟩

end GaiMua.Method
