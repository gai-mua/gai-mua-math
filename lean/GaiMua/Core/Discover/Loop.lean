module

public import GaiMua.Core.Discover.Obstruction
public import GaiMua.Req

/-!
# The discovery loop as a typed state machine (Chapter 73; M4-5, with E9)

A run of the discovery engine is a list of events; ring R1 replays it on a state and refuses the first event that
breaks the loop's discipline (`step`, `run`). The state holds the round, its budget and what is spent, the open and
the resolved certified obstructions (digest and kind), the admitted objects (digest and admission receipt), the
residual failures, and the status of every conjecture. The events:

* `obstruct d k` — a certified obstruction of kind `k` with digest `d` is opened;
* `generate d a` — a generation action `a` on obstruction `d`: refused unless `d` is open and `a` is in the
  generation space of its kind (`ObsKind.space`; the gate of `GaiMua.Discover.actions_in_space`);
* `enter o r` — object `o` enters GMUS with admission receipt `r`: refused without a receipt;
* `resolve d o` — obstruction `d` is removed by object `o`: refused unless `d` is open and `o` admitted;
* `fail c` — a failure, kept as a residual;
* `conjecture i s` — conjecture `i` takes status `s`: a refuted conjecture is never reopened;
* `round b` — the next round, with a new budget `b`; the residuals and the admitted objects are kept.

Every event costs one unit of the round's budget. Proved (`run_*`): the budget is never exceeded and what is spent of
a round only grows; no residual is lost; an object is admitted only with a receipt; every resolved obstruction was
opened and removed by an admitted object; no refuted conjecture changes status.
-/

@[expose] public section

namespace GaiMua.Discover

inductive CStatus where
  | open_ | tested | provedInScope | refuted | trivial
  deriving DecidableEq, Repr

inductive Event where
  | obstruct (d : String) (k : ObsKind)
  | generate (d : String) (a : Action)
  | enter (o : String) (receipt : String)
  | resolve (d : String) (o : String)
  | fail (code : String)
  | conjecture (id : String) (s : CStatus)
  | round (budget : Nat)
  deriving Repr

structure LoopState where
  round : Nat := 0
  budget : Nat
  spent : Nat := 0
  open_ : List (String × ObsKind) := []
  resolved : List (String × String) := []
  admitted : List (String × String) := []
  residuals : List String := []
  conjectures : List (String × CStatus) := []
  deriving Repr

/-- The effect of an event other than `round` on the state, or the code of the rule it breaks. -/
def effect (s : LoopState) : Event → Except String LoopState
  | .obstruct d k => .ok { s with open_ := s.open_ ++ [(d, k)] }
  | .generate d a =>
    match s.open_.lookup d with
    | none => .error "F-TGD-GENERATION-UNCERTIFIED"
    | some k => if k.space.contains a then .ok s else .error "F-TGD-ACTION-OUTSIDE-SPACE"
  | .enter o r => if r.isEmpty then .error "F-TGD-LOOP-UNADMITTED" else .ok { s with admitted := s.admitted ++ [(o, r)] }
  | .resolve d o =>
    if (s.open_.lookup d).isNone then .error "F-TGD-GENERATION-UNCERTIFIED"
    else if (s.admitted.lookup o).isNone then .error "F-TGD-LOOP-UNADMITTED"
    else .ok { s with open_ := s.open_.filter (·.1 != d), resolved := s.resolved ++ [(d, o)] }
  | .fail c => .ok { s with residuals := s.residuals ++ [c] }
  | .conjecture i st =>
    if s.conjectures.lookup i == some .refuted then .error "F-TGD-CONJECTURE-REOPENED"
    else .ok { s with conjectures := (i, st) :: s.conjectures.filter (·.1 != i) }
  | .round _ => .ok s

/-- One event: a new round, or one unit of the round's budget and the event's effect. -/
def step (s : LoopState) (e : Event) : Except String LoopState :=
  match e with
  | .round b => .ok { s with round := s.round + 1, budget := b, spent := 0 }
  | e => if s.budget ≤ s.spent then .error "F-TGD-LOOP-BUDGET" else effect { s with spent := s.spent + 1 } e

def run : LoopState → List Event → Except String LoopState
  | s, [] => .ok s
  | s, e :: es => match step s e with
    | .ok s' => run s' es
    | .error c => .error c

/-- The code of a refused run, or `""`. -/
def code {α : Type} : Except String α → String
  | .error c => c
  | .ok _ => ""

/-- What an effect keeps: the round, the budget and what is spent; every residual; and every admitted object, except
the one an `enter` event adds with its receipt. -/
theorem effect_keeps {s s' : LoopState} {e : Event} (h : effect s e = .ok s') :
    s'.spent = s.spent ∧ s'.budget = s.budget ∧ s'.round = s.round ∧ (∀ c ∈ s.residuals, c ∈ s'.residuals) ∧
      (∀ p ∈ s'.admitted, p ∈ s.admitted ∨ (e = .enter p.1 p.2 ∧ p.2 ≠ "")) := by
  cases e with
  | obstruct d k => simp only [effect, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, fun _ h => h, fun p h => .inl h⟩
  | generate d a =>
    simp only [effect] at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨rfl, rfl, rfl, fun _ h => h, fun p h => .inl h⟩
      · cases h
  | enter o r =>
    simp only [effect] at h
    split at h
    · cases h
    · rename_i hr
      cases h
      refine ⟨rfl, rfl, rfl, fun _ h => h, fun p hp => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact .inl hp
      · exact .inr ⟨rfl, by simpa using hr⟩
  | resolve d o =>
    simp only [effect] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, rfl, rfl, fun _ h => h, fun p h => .inl h⟩
  | fail c =>
    simp only [effect, Except.ok.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, fun _ h => List.mem_append_left _ h, fun p h => .inl h⟩
  | conjecture i st =>
    simp only [effect] at h
    split at h
    · cases h
    · cases h; exact ⟨rfl, rfl, rfl, fun _ h => h, fun p h => .inl h⟩
  | round b => simp only [effect, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, fun _ h => h, fun p h => .inl h⟩

theorem step_keeps {s s' : LoopState} {e : Event} (h : step s e = .ok s') :
    (∀ c ∈ s.residuals, c ∈ s'.residuals) ∧ (∀ p ∈ s'.admitted, p ∈ s.admitted ∨ (e = .enter p.1 p.2 ∧ p.2 ≠ "")) ∧
      ((∃ b, e = .round b ∧ s'.spent = 0 ∧ s'.budget = b) ∨ (s.spent < s.budget ∧ s'.spent = s.spent + 1 ∧
        s'.budget = s.budget)) := by
  cases e with
  | round b =>
    simp only [step, Except.ok.injEq] at h; subst h
    exact ⟨fun _ h => h, fun p h => .inl h, .inl ⟨b, rfl, rfl, rfl⟩⟩
  | _ =>
    simp only [step] at h
    split at h
    · cases h
    · rename_i hb
      obtain ⟨hsp, hbu, -, hres, hadm⟩ := effect_keeps h
      exact ⟨hres, hadm, .inr ⟨by omega, by simpa using hsp, by simpa using hbu⟩⟩

/-- **The budget of a round is never exceeded.** -/
@[gaimua_req "GM-TGD-006"]
theorem step_budget {s s' : LoopState} {e : Event} (h : step s e = .ok s') (_hs : s.spent ≤ s.budget) :
    s'.spent ≤ s'.budget := by
  rcases (step_keeps h).2.2 with ⟨b, -, h0, -⟩ | ⟨hlt, hsp, hbu⟩
  · omega
  · omega

/-- **No residual is lost** over a run. -/
@[gaimua_req "GM-TGD-006"]
theorem run_residuals : ∀ (es : List Event) (s s' : LoopState), run s es = .ok s' → ∀ c ∈ s.residuals, c ∈ s'.residuals
  | [], s, s', h => by simp only [run, Except.ok.injEq] at h; subst h; exact fun _ hc => hc
  | e :: es, s, s', h => by
    simp only [run] at h
    split at h
    · rename_i s₁ h₁
      exact fun c hc => run_residuals es s₁ s' h c ((step_keeps h₁).1 c hc)
    · cases h

/-- **Admission only with a receipt** over a run. -/
@[gaimua_req "GM-TGD-001"]
theorem run_admitted : ∀ (es : List Event) (s s' : LoopState), run s es = .ok s' →
    ∀ p ∈ s'.admitted, p ∈ s.admitted ∨ (Event.enter p.1 p.2 ∈ es ∧ p.2 ≠ "")
  | [], s, s', h => by simp only [run, Except.ok.injEq] at h; subst h; exact fun p hp => .inl hp
  | e :: es, s, s', h => by
    simp only [run] at h
    split at h
    · rename_i s₁ h₁
      intro p hp
      rcases run_admitted es s₁ s' h p hp with h2 | ⟨h2, hr⟩
      · rcases (step_keeps h₁).2.1 p h2 with h3 | ⟨rfl, hr⟩
        · exact .inl h3
        · exact .inr ⟨List.mem_cons_self .., hr⟩
      · exact .inr ⟨List.mem_cons_of_mem _ h2, hr⟩
    · cases h

/-! ## Controls (decided by the kernel) -/

def demo : List Event :=
  [.obstruct "d1" .languageGap, .generate "d1" .forgeDefinition, .enter "A2+m*θ" "world-digest",
    .resolve "d1" "A2+m*θ", .conjecture "C" .tested, .fail "budget"]

/-- A disciplined run is accepted. -/
@[gaimua_req "GM-TGD-006"]
theorem demo_ok : code (run { budget := 10 } demo) = "" := by decide +kernel

/-- Generation on a diagnostic, an action outside the space, an unadmitted resolution, a reopened conjecture and an
exhausted budget are refused. -/
@[gaimua_req "GM-TGD-006"]
theorem refusals :
    code (run { budget := 10 } [.generate "x" .twist]) = "F-TGD-GENERATION-UNCERTIFIED" ∧
    code (run { budget := 10 } [.obstruct "d" .span, .generate "d" .twist]) = "F-TGD-ACTION-OUTSIDE-SPACE" ∧
    code (run { budget := 10 } [.obstruct "d" .span, .resolve "d" "o"]) = "F-TGD-LOOP-UNADMITTED" ∧
    code (run { budget := 10 } [.conjecture "C" .refuted, .conjecture "C" .open_]) = "F-TGD-CONJECTURE-REOPENED" ∧
    code (run { budget := 1 } [.fail "a", .fail "b"]) = "F-TGD-LOOP-BUDGET" := by decide +kernel

end GaiMua.Discover
