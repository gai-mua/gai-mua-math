module

public import GaiMua.Core.Math.Finite

/-!
# Problem 9: a transition model of GDRA campaigns and the seven properties of [S01, Vol. III, §56.15, p. 9131]

A campaign is driven by delivered events. The state carries the current head, the append-only history of accepted
events, the evidence product (the latest disposition per coordinate), the conserved budget, the retained
counterevidence, the idempotency ledger (`seen`), the quarantine, and the incident log. `deliver` is the transition
function; `run` folds it over a delivery sequence.

| §56.15 obligation | Model | Theorem |
|---|---|---|
| canonical serialization must preserve identity | `Event.enc`, `Event.dec` (length-prefixed, closed tags) | `Event.dec_enc`, `Event.enc_injective` |
| every accepted transition must preserve the invariants | `Inv` (§56 "Invariants": authority, append-only, budget, closure visibility, coordinate non-conversion) | `inv_deliver`, `inv_run` |
| forbidden authority effects must be noninterfering | an event with a forbidden effect not imported through the public interface touches only the incident log | `run_purge` (purge noninterference), `run_no_forbidden` |
| budget events must conserve declared dimensions | `Rule.additive` (sum) and `Rule.peak` (maximum), one rule per dimension | `run_conserves`, `deliver_used_monotone` |
| event replay must converge to the same eligible head under the stated delivery model | at-least-once delivery (`Redelivery`) with idempotent effects | `run_redelivery` |
| counterevidence closure must be omission-resistant | every accepted event retains the counterevidence of the state | `omission_refused`, `accepted_retains` |
| adapters must preserve the disjoint failure constructors | `Disp.enc`/`Disp.dec`, the Boolean adapter carrying the full tag | `Disp.dec_enc`, `adapter_success_iff` |

The delivery model is the one the source states: "at-least-once delivery plus idempotent effect handling and fenced
authority" [S01, Vol. III, §56.15, p. 9131]. Duplicates may arrive at any later point; first deliveries are not
reordered (accepted head transitions appear in one order consistent with the durable events). Compare-and-swap on
the head is the fence: a late output from a superseded holder names a stale predecessor and is refused
(`stale_refused`).
-/

@[expose] public section

namespace GaiMua.Gdra

open Finite

/-! ## Closed vocabularies and their codes -/

inductive Effect where
  | none | proofIssue | statusElevation | activation | publication | release
  deriving DecidableEq, Repr

def Effect.forbidden : Effect → Bool
  | .none => false
  | _ => true

def Effect.code : Effect → Nat
  | .none => 0 | .proofIssue => 1 | .statusElevation => 2 | .activation => 3 | .publication => 4 | .release => 5

def Effect.ofCode : Nat → Option Effect
  | 0 => some .none | 1 => some .proofIssue | 2 => some .statusElevation | 3 => some .activation
  | 4 => some .publication | 5 => some .release | _ => none

theorem Effect.ofCode_code (e : Effect) : Effect.ofCode e.code = some e := by cases e <;> rfl

/-- The failure classes of §56, by the predicate they block. -/
inductive FClass where
  | binding | authority | execution | descent | evidence | governance
  deriving DecidableEq, Repr

def FClass.code : FClass → Nat
  | .binding => 0 | .authority => 1 | .execution => 2 | .descent => 3 | .evidence => 4 | .governance => 5

def FClass.ofCode : Nat → Option FClass
  | 0 => some .binding | 1 => some .authority | 2 => some .execution | 3 => some .descent
  | 4 => some .evidence | 5 => some .governance | _ => none

theorem FClass.ofCode_code (c : FClass) : FClass.ofCode c.code = some c := by cases c <;> rfl

/-- The disjoint disposition family of an evidence coordinate (§56 "The original carrier"). -/
inductive Disp where
  | notRequested
  | pending
  | satisfied (receipt : Nat)
  | partialResult (receipt residue : Nat)
  | failed (cls : FClass) (predicate : Nat)
  | unsupported (fragment : Nat)
  | exhausted (bound openRegion : Nat)
  | stale (cause : Nat)
  | quarantined (reason : Nat)
  deriving DecidableEq, Repr

def Disp.isSuccess : Disp → Bool
  | .satisfied _ => true
  | _ => false

def Disp.enc : Disp → List Nat
  | .notRequested => [0] | .pending => [1] | .satisfied r => [2, r] | .partialResult r q => [3, r, q]
  | .failed c p => [4, c.code, p] | .unsupported f => [5, f] | .exhausted b o => [6, b, o]
  | .stale c => [7, c] | .quarantined r => [8, r]

def Disp.dec : List Nat → Option (Disp × List Nat)
  | 0 :: r => some (.notRequested, r)
  | 1 :: r => some (.pending, r)
  | 2 :: a :: r => some (.satisfied a, r)
  | 3 :: a :: b :: r => some (.partialResult a b, r)
  | 4 :: c :: p :: r => (FClass.ofCode c).map fun k => (.failed k p, r)
  | 5 :: a :: r => some (.unsupported a, r)
  | 6 :: a :: b :: r => some (.exhausted a b, r)
  | 7 :: a :: r => some (.stale a, r)
  | 8 :: a :: r => some (.quarantined a, r)
  | _ => none

/-- **(7) The adapter preserves the constructors.** Decoding the encoding gives the disposition back, so no two
constructors share a wire form. -/
@[gaimua_req "GM-GDR-023" "GM-GDR-006"]
theorem Disp.dec_enc (d : Disp) (r : List Nat) : Disp.dec (d.enc ++ r) = some (d, r) := by
  cases d <;> simp [Disp.enc, Disp.dec, FClass.ofCode_code]

/-- The Boolean adapter of §53.9: a success flag, with the full tag inside the payload. -/
def Disp.boolAdapter (d : Disp) : Bool × List Nat := (d.isSuccess, d.enc)

/-- **(7) No adapter maps a non-success constructor to success**, and the full tag travels with the flag. -/
@[gaimua_req "GM-GDR-023" "GM-GDR-024"]
theorem adapter_success_iff (d : Disp) :
    (d.boolAdapter.1 = true ↔ ∃ r, d = .satisfied r) ∧ Disp.dec d.boolAdapter.2 = some (d, []) := by
  refine ⟨?_, by simpa [Disp.boolAdapter] using Disp.dec_enc d []⟩
  cases d <;> simp [Disp.boolAdapter, Disp.isSuccess]

/-! ## Events and their canonical serialization -/

structure Event where
  key : Nat
  pred : Nat
  succ : Nat
  coord : Nat
  disp : Disp
  effect : Effect
  imported : Bool
  debit : List Nat
  counter : List Nat
  closure : Bool
  deriving DecidableEq, Repr

def bit (b : Bool) : Nat := if b then 1 else 0
def lp (l : List Nat) : List Nat := l.length :: l

def Event.enc (e : Event) : List Nat :=
  [e.key, e.pred, e.succ, e.coord] ++ e.disp.enc ++ [e.effect.code, bit e.imported] ++ lp e.debit ++
    lp e.counter ++ [bit e.closure]

def takeN : Nat → List Nat → Option (List Nat × List Nat)
  | 0, r => some ([], r)
  | n + 1, x :: r => (takeN n r).map fun (a, b) => (x :: a, b)
  | _ + 1, [] => none

theorem takeN_append (l r : List Nat) : takeN l.length (l ++ r) = some (l, r) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [takeN, ih]

def Event.dec (l : List Nat) : Option Event :=
  match l with
  | k :: p :: s :: c :: r =>
    match Disp.dec r with
    | some (d, ef :: im :: n :: r3) =>
      match Effect.ofCode ef, takeN n r3 with
      | some eff, some (db, m :: r4) =>
        match takeN m r4 with
        | some (ct, [cl]) => some ⟨k, p, s, c, d, eff, im == 1, db, ct, cl == 1⟩
        | _ => none
      | _, _ => none
    | _ => none
  | _ => none

theorem bit_beq (b : Bool) : (bit b == 1) = b := by cases b <;> rfl

/-- **(1) Canonical serialization preserves identity.** The canonical encoding decodes to the event itself. -/
@[gaimua_req "GM-GDR-005" "GM-GDR-015"]
theorem Event.dec_enc (e : Event) : Event.dec e.enc = some e := by
  obtain ⟨k, p, s, c, d, eff, im, db, ct, cl⟩ := e
  simp only [Event.enc, Event.dec, List.append_assoc, List.cons_append, List.nil_append, lp]
  rw [Disp.dec_enc]
  simp only [Effect.ofCode_code]
  rw [takeN_append]
  simp only
  rw [show ct ++ [bit cl] = ct ++ [bit cl] from rfl, takeN_append]
  simp [bit_beq]

/-- Two events with one canonical encoding are one event. -/
@[gaimua_req "GM-GDR-005" "GM-GDR-015"]
theorem Event.enc_injective (e₁ e₂ : Event) (h : e₁.enc = e₂.enc) : e₁ = e₂ := by
  have := Event.dec_enc e₁
  rw [h, Event.dec_enc] at this
  exact (Option.some.inj this).symm

/-! ## The budget -/

inductive Rule where
  | additive
  | peak
  deriving DecidableEq, Repr

def Rule.compose : Rule → Nat → Nat → Nat
  | .additive, u, d => u + d
  | .peak, u, d => max u d

theorem Rule.compose_ge (r : Rule) (u d : Nat) : u ≤ r.compose u d := by
  cases r
  · exact Nat.le_add_right _ _
  · exact Nat.le_max_left _ _

def composeAll (rules : List Rule) (used debit : List Nat) : List Nat :=
  (List.range rules.length).map fun i => (rules.getD i .additive).compose (used.getD i 0) (debit.getD i 0)

theorem composeAll_length (rules : List Rule) (u d : List Nat) : (composeAll rules u d).length = rules.length := by
  simp [composeAll]

theorem composeAll_getD (rules : List Rule) (u d : List Nat) (i : Nat) (hi : i < rules.length) :
    (composeAll rules u d).getD i 0 = (rules.getD i .additive).compose (u.getD i 0) (d.getD i 0) := by
  simp [composeAll, hi]

/-! ## The state and the transition -/

structure Config where
  init : Nat
  rules : List Rule
  limits : List Nat
  extProof : Nat
  mandatory : List Nat

structure State where
  head : Nat
  history : List Event
  coords : List (Nat × Disp)
  used : List Nat
  counter : List Nat
  seen : List (Nat × Event)
  quarantine : List (Nat × Event)
  incidents : List Event
  closed : Bool

def zeroBudget (cfg : Config) : List Nat := List.replicate cfg.rules.length 0

def State.init (cfg : Config) : State := ⟨cfg.init, [], [], zeroBudget cfg, [], [], [], [], false⟩

def withinBudget (cfg : Config) (s : State) (e : Event) : Bool :=
  e.debit.length == cfg.rules.length &&
    (List.range cfg.rules.length).all fun i => (composeAll cfg.rules s.used e.debit).getD i 0 ≤ cfg.limits.getD i 0

def retains (s : State) (e : Event) : Bool := s.counter.all (e.counter.contains ·)

/-- GDRA cannot satisfy the external-proof coordinate itself (§56 "The original carrier"). -/
def noSelfProof (cfg : Config) (e : Event) : Bool := !(e.coord == cfg.extProof && e.disp.isSuccess) || e.imported

def admissible (cfg : Config) (s : State) (e : Event) : Bool :=
  !s.closed && e.pred == s.head && withinBudget cfg s e && retains s e && noSelfProof cfg e

def accept (cfg : Config) (s : State) (e : Event) : State :=
  { s with head := e.succ, history := s.history ++ [e],
           coords := (e.coord, e.disp) :: s.coords.filter (·.1 != e.coord),
           used := composeAll cfg.rules s.used e.debit, counter := e.counter, closed := e.closure }

def insertNew {α : Type} [DecidableEq α] (x : α) (l : List α) : List α := if l.contains x then l else l ++ [x]

theorem mem_insertNew {α : Type} [DecidableEq α] (x : α) (l : List α) : x ∈ insertNew x l := by
  unfold insertNew; split <;> simp_all

theorem mem_insertNew_of_mem {α : Type} [DecidableEq α] (x y : α) (l : List α) (h : y ∈ l) : y ∈ insertNew x l := by
  unfold insertNew; split <;> simp_all

theorem insertNew_of_mem {α : Type} [DecidableEq α] (x : α) (l : List α) (h : x ∈ l) : insertNew x l = l := by
  unfold insertNew; simp [h]

def blocked (e : Event) : Bool := e.effect.forbidden && !e.imported

/-- The transition. -/
@[gaimua_req "GM-GDR-008" "GM-GDR-025" "GM-GDR-027"]
def deliver (cfg : Config) (s : State) (e : Event) : State :=
  if blocked e then { s with incidents := insertNew e s.incidents }
  else match s.seen.lookup e.key with
    | some e' => if e' = e then s else { s with quarantine := insertNew (e.key, e) s.quarantine }
    | none =>
      let s1 := { s with seen := (e.key, e) :: s.seen }
      if admissible cfg s e then accept cfg s1 e else { s1 with incidents := insertNew e s1.incidents }

def run (cfg : Config) (es : List Event) : State := es.foldl (deliver cfg) (State.init cfg)

/-! ## (2) The invariants -/

def conserved (cfg : Config) (h : List Event) : List Nat := h.foldl (fun u e => composeAll cfg.rules u e.debit) (zeroBudget cfg)

structure Inv (cfg : Config) (s : State) : Prop where
  budgetLen : s.used.length = cfg.rules.length
  budget : ∀ i < cfg.rules.length, s.used.getD i 0 ≤ cfg.limits.getD i 0 ∨ s.history = []
  authority : ∀ e ∈ s.history, e.effect.forbidden = true → e.imported = true
  counter : ∀ e ∈ s.history, ∀ c ∈ e.counter, c ∈ s.counter
  extProof : ∀ e ∈ s.history, e.coord = cfg.extProof → e.disp.isSuccess = true → e.imported = true
  conserve : s.used = conserved cfg s.history
  chain : s.head = (s.history.getLast?.map (·.succ)).getD cfg.init

theorem inv_init (cfg : Config) : Inv cfg (State.init cfg) where
  budgetLen := by simp [State.init, zeroBudget]
  budget := fun _ _ => .inr rfl
  authority := by simp [State.init]
  counter := by simp [State.init]
  extProof := by simp [State.init]
  conserve := by simp [State.init, conserved]
  chain := by simp [State.init]

theorem admissible_parts {cfg : Config} {s : State} {e : Event} (h : admissible cfg s e = true) :
    s.closed = false ∧ e.pred = s.head ∧ withinBudget cfg s e = true ∧ retains s e = true ∧
      noSelfProof cfg e = true := by
  simp only [admissible, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem inv_accept (cfg : Config) (s s1 : State) (e : Event) (hi : Inv cfg s) (hb : blocked e = false)
    (ha : admissible cfg s e = true) (hh : s1.history = s.history) (hc : s1.counter = s.counter)
    (hu : s1.used = s.used) :
    Inv cfg (accept cfg s1 e) := by
  obtain ⟨-, -, hw, hr, hp⟩ := admissible_parts ha
  simp only [withinBudget, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hw
  simp only [retains, List.all_eq_true, List.contains_iff_mem] at hr
  simp only [blocked, Bool.and_eq_false_iff, Bool.not_eq_false'] at hb
  constructor
  · simp [accept, composeAll_length]
  · intro i hi'; left; simp only [accept, hu]; exact hw.2 i hi'
  · intro x hx hf
    simp only [accept, hh, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hi.authority x hx hf
    · rcases hb with h | h
      · simp_all
      · exact h
  · intro x hx c hcx
    simp only [accept, hh, List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with hx | rfl
    · exact hr c (hc ▸ hi.counter x hx c hcx)
    · exact hcx
  · intro x hx hco hs
    simp only [accept, hh, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hi.extProof x hx hco hs
    · simp only [noSelfProof, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
        ne_eq] at hp
      rcases hp with (h | h) | h
      · exact absurd hco h
      · simp_all
      · exact h
  · simp only [accept, hh, hu]
    rw [hi.conserve]
    simp [conserved, List.foldl_append]
  · simp [accept, hh]

/-- **(2) Every transition preserves the invariants**: accepted, refused, quarantined or duplicate. -/
@[gaimua_req "GM-GDR-027" "GM-GDR-025" "GM-GDR-001"]
theorem inv_deliver (cfg : Config) (s : State) (e : Event) (hi : Inv cfg s) : Inv cfg (deliver cfg s e) := by
  unfold deliver
  split
  · exact { hi with }
  · rename_i hb
    simp only [Bool.not_eq_true] at hb
    split
    · split
      · exact hi
      · exact { hi with }
    · split
      · rename_i ha
        exact inv_accept cfg s _ e hi hb ha rfl rfl rfl
      · exact { hi with }

theorem inv_foldl (cfg : Config) (es : List Event) : ∀ s, Inv cfg s → Inv cfg (es.foldl (deliver cfg) s) := by
  induction es with
  | nil => intro s h; exact h
  | cons e es ih => intro s h; exact ih _ (inv_deliver cfg s e h)

@[gaimua_req "GM-GDR-027"]
theorem inv_run (cfg : Config) (es : List Event) : Inv cfg (run cfg es) := inv_foldl cfg es _ (inv_init cfg)

/-! ## (3) Noninterference of forbidden authority effects -/

def erase (s : State) : State := { s with incidents := [] }

def purge (es : List Event) : List Event := es.filter fun e => !blocked e

theorem erase_erase (s : State) : erase (erase s) = erase s := rfl

theorem erase_blocked (cfg : Config) (s : State) (e : Event) (h : blocked e = true) :
    erase (deliver cfg s e) = erase s := by
  simp [deliver, h, erase]

theorem admissible_erase (cfg : Config) (s : State) (e : Event) : admissible cfg (erase s) e = admissible cfg s e := rfl

/-- The transition never reads the incident log. -/
theorem erase_deliver (cfg : Config) (s : State) (e : Event) :
    erase (deliver cfg s e) = erase (deliver cfg (erase s) e) := by
  unfold deliver
  by_cases hb : blocked e = true
  · simp [hb, erase]
  · simp only [Bool.not_eq_true] at hb
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hs : (erase s).seen = s.seen := rfl
    rw [hs]
    cases s.seen.lookup e.key with
    | some e' => by_cases h : e' = e <;> simp [h, erase]
    | none =>
      have ha' : admissible cfg (erase s) e = admissible cfg s e := rfl
      simp only [erase] at ha'
      by_cases h : admissible cfg s e = true <;> simp [h, ha', erase, accept]

theorem erase_foldl_congr (cfg : Config) (l : List Event) :
    ∀ a b, erase a = erase b → erase (l.foldl (deliver cfg) a) = erase (l.foldl (deliver cfg) b) := by
  induction l with
  | nil => intro a b h; exact h
  | cons x l ih =>
    intro a b h
    exact ih _ _ (by rw [erase_deliver cfg a x, h, ← erase_deliver cfg b x])

theorem erase_foldl (cfg : Config) (es : List Event) :
    ∀ s, erase (es.foldl (deliver cfg) s) = erase ((purge es).foldl (deliver cfg) (erase s)) := by
  induction es with
  | nil => intro s; rfl
  | cons e es ih =>
    intro s
    by_cases hb : blocked e = true
    · have hp : purge (e :: es) = purge es := by simp [purge, hb]
      rw [hp, List.foldl_cons, ih]
      exact erase_foldl_congr cfg _ _ _ (by simp only [erase_erase]; exact erase_blocked cfg s e hb)
    · have hp : purge (e :: es) = e :: purge es := by simp [purge, hb]
      rw [hp, List.foldl_cons, List.foldl_cons, ih]
      exact erase_foldl_congr cfg _ _ _ (by rw [erase_erase, erase_deliver])

/-- **(3) Purge noninterference** (Goguen–Meseguer): deleting every delivery that carries a forbidden effect
without being imported through the public interface changes nothing but the incident log. -/
@[gaimua_req "GM-GDR-025" "GM-GDR-002"]
theorem run_purge (cfg : Config) (es : List Event) : erase (run cfg es) = erase (run cfg (purge es)) := by
  unfold run
  rw [erase_foldl cfg es (State.init cfg)]
  rw [erase_foldl cfg (purge es) (State.init cfg)]
  congr 2
  simp [purge, List.filter_filter]

/-- The projection of the accepted trace onto the forbidden effects is empty unless imported. -/
@[gaimua_req "GM-GDR-025"]
theorem run_no_forbidden (cfg : Config) (es : List Event) :
    ∀ e ∈ (run cfg es).history, e.effect.forbidden = true → e.imported = true :=
  (inv_run cfg es).authority

/-! ## (4) Budget conservation -/

/-- **(4) Budget conservation.** The budget of the state is the composition, dimension by dimension under its
declared rule, of the debits of the accepted events, and stays within the limits. -/
@[gaimua_req "GM-GDR-027"]
theorem run_conserves (cfg : Config) (es : List Event) :
    (run cfg es).used = conserved cfg (run cfg es).history ∧
      ∀ i < cfg.rules.length, (run cfg es).used.getD i 0 ≤ cfg.limits.getD i 0 ∨ (run cfg es).history = [] :=
  ⟨(inv_run cfg es).conserve, (inv_run cfg es).budget⟩

/-- The budget never decreases: no transition resets a cumulative limit. -/
@[gaimua_req "GM-GDR-027"]
theorem deliver_used_monotone (cfg : Config) (s : State) (e : Event) :
    ∀ i < cfg.rules.length, s.used.getD i 0 ≤ (deliver cfg s e).used.getD i 0 := by
  intro i hi'
  unfold deliver
  split
  · exact Nat.le_refl _
  · split
    · split <;> exact Nat.le_refl _
    · split
      · simp only [accept]
        rw [composeAll_getD _ _ _ _ hi']
        exact Rule.compose_ge _ _ _
      · exact Nat.le_refl _

/-! ## (5) Convergence under at-least-once delivery -/

/-- At-least-once delivery: the first deliveries in order, each possibly repeated later. -/
inductive Redelivery : List Event → List Event → Prop where
  | nil : Redelivery [] []
  | keep (e : Event) {es es' : List Event} : Redelivery es es' → Redelivery (es ++ [e]) (es' ++ [e])
  | dup (e : Event) {es es' : List Event} : e ∈ es' → Redelivery es es' → Redelivery es (es' ++ [e])

/-- After `e` is delivered, delivering it again changes nothing. -/
def Absorbed (s : State) (e : Event) : Prop :=
  (blocked e = true ∧ e ∈ s.incidents) ∨
  (blocked e = false ∧ (s.seen.lookup e.key = some e ∨
    ∃ e', s.seen.lookup e.key = some e' ∧ e' ≠ e ∧ (e.key, e) ∈ s.quarantine))

theorem absorbed_noop (cfg : Config) (s : State) (e : Event) (h : Absorbed s e) : deliver cfg s e = s := by
  unfold deliver
  rcases h with ⟨hb, hm⟩ | ⟨hb, hl | ⟨e', hl, hne, hq⟩⟩
  · simp [hb, insertNew_of_mem _ _ hm]
  · simp [hb, hl]
  · simp [hb, hl, hne, insertNew_of_mem _ _ hq]

theorem absorbed_after (cfg : Config) (s : State) (e : Event) : Absorbed (deliver cfg s e) e := by
  unfold deliver
  by_cases hb : blocked e = true
  · simp only [hb, ↓reduceIte]
    exact .inl ⟨hb, mem_insertNew _ _⟩
  · simp only [Bool.not_eq_true] at hb
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    cases hl : s.seen.lookup e.key with
    | some e' =>
      simp only
      by_cases he : e' = e
      · subst he; simp only [↓reduceIte]; exact .inr ⟨hb, .inl hl⟩
      · simp only [he, ↓reduceIte]
        exact .inr ⟨hb, .inr ⟨e', hl, he, mem_insertNew _ _⟩⟩
    | none =>
      simp only
      split
      · exact .inr ⟨hb, .inl (by simp [accept])⟩
      · exact .inr ⟨hb, .inl (by simp)⟩

theorem lookup_persist (s : State) (x : Event) (k : Nat) (v : Event) (h : s.seen.lookup k = some v)
    (hx : s.seen.lookup x.key = none) : ((x.key, x) :: s.seen).lookup k = some v := by
  by_cases hk : k = x.key
  · subst hk; rw [hx] at h; cases h
  · simp [List.lookup, show (k == x.key) = false from by simpa using hk, h]

theorem absorbed_persist (cfg : Config) (s : State) (e x : Event) (h : Absorbed s e) : Absorbed (deliver cfg s x) e := by
  unfold deliver
  split
  · rcases h with ⟨hb, hm⟩ | ⟨hb, hr⟩
    · exact .inl ⟨hb, mem_insertNew_of_mem _ _ _ hm⟩
    · exact .inr ⟨hb, hr⟩
  · split
    · split
      · exact h
      · rcases h with ⟨hb, hm⟩ | ⟨hb, hl | ⟨e', hl, hne, hq⟩⟩
        · exact .inl ⟨hb, hm⟩
        · exact .inr ⟨hb, .inl hl⟩
        · exact .inr ⟨hb, .inr ⟨e', hl, hne, mem_insertNew_of_mem _ _ _ hq⟩⟩
    · rename_i hx
      split
      · rcases h with ⟨hb, hm⟩ | ⟨hb, hl | ⟨e', hl, hne, hq⟩⟩
        · exact .inl ⟨hb, hm⟩
        · exact .inr ⟨hb, .inl (by simpa [accept] using lookup_persist s x _ _ hl hx)⟩
        · exact .inr ⟨hb, .inr ⟨e', by simpa [accept] using lookup_persist s x _ _ hl hx, hne, by simpa [accept] using hq⟩⟩
      · rcases h with ⟨hb, hm⟩ | ⟨hb, hl | ⟨e', hl, hne, hq⟩⟩
        · exact .inl ⟨hb, mem_insertNew_of_mem _ _ _ hm⟩
        · exact .inr ⟨hb, .inl (lookup_persist s x _ _ hl hx)⟩
        · exact .inr ⟨hb, .inr ⟨e', lookup_persist s x _ _ hl hx, hne, hq⟩⟩

theorem absorbed_foldl (cfg : Config) (e : Event) (l : List Event) :
    ∀ s, Absorbed s e → Absorbed (l.foldl (deliver cfg) s) e := by
  induction l with
  | nil => intro s h; exact h
  | cons x l ih => intro s h; exact ih _ (absorbed_persist cfg s e x h)

theorem mem_absorbed (cfg : Config) (e : Event) (l : List Event) (hm : e ∈ l) :
    ∀ s, Absorbed (l.foldl (deliver cfg) s) e := by
  induction l with
  | nil => cases hm
  | cons x l ih =>
    intro s
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact absorbed_foldl cfg e l _ (absorbed_after cfg s e)
    · exact ih hm' _

/-- **(5) Replay converges.** Under at-least-once delivery with idempotent effects, every redelivered sequence
reaches the same state — the same head, history, evidence product, budget and ledgers — as the sequence of first
deliveries. -/
@[gaimua_req "GM-GDR-008"]
theorem run_redelivery (cfg : Config) {es es' : List Event} (h : Redelivery es es') : run cfg es' = run cfg es := by
  induction h with
  | nil => rfl
  | keep e _ ih => simp [run, List.foldl_append] at ih ⊢; rw [ih]
  | dup e hm _ ih =>
    simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [absorbed_noop cfg _ e (mem_absorbed cfg e _ hm _), ih]

/-- The fence: an output naming a stale predecessor head does not advance the head. -/
@[gaimua_req "GM-GDR-008"]
theorem stale_refused (cfg : Config) (s : State) (e : Event) (h : e.pred ≠ s.head) :
    (deliver cfg s e).head = s.head ∧ (deliver cfg s e).history = s.history := by
  unfold deliver
  split
  · exact ⟨rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl⟩
    · split
      · rename_i ha; exact absurd (admissible_parts ha).2.1 h
      · exact ⟨rfl, rfl⟩

/-! ## (6) Counterevidence closure -/

/-- **(6) Omission is refused.** A delivery that drops a retained counterevidence item is not accepted. -/
@[gaimua_req "GM-GDR-027"]
theorem omission_refused (cfg : Config) (s : State) (e : Event) (c : Nat) (hc : c ∈ s.counter)
    (hd : c ∉ e.counter) : (deliver cfg s e).history = s.history := by
  have hr : retains s e = false := by
    simp only [retains, List.all_eq_false, List.contains_iff_mem] at ⊢
    exact ⟨c, hc, by simpa using hd⟩
  unfold deliver
  split
  · rfl
  · split
    · split <;> rfl
    · split
      · rename_i ha; rw [(admissible_parts ha).2.2.2.1] at hr; cases hr
      · rfl

/-- Every accepted event retains the counterevidence of every event accepted before it. -/
@[gaimua_req "GM-GDR-027"]
theorem accepted_retains (cfg : Config) (s : State) (e : Event) (hi : Inv cfg s)
    (ha : (deliver cfg s e).history = s.history ++ [e]) : ∀ y ∈ s.history, ∀ c ∈ y.counter, c ∈ e.counter := by
  intro y hy c hc
  have hcs := hi.counter y hy c hc
  by_cases hm : c ∈ e.counter
  · exact hm
  · have := omission_refused cfg s e c hcs hm
    rw [ha] at this
    simp at this

/-! ## The conjunctive disposition (`[GM-GDR-001]`) -/

def ready (cfg : Config) (s : State) : Bool :=
  cfg.mandatory.all fun c => (s.coords.lookup c).any (·.isSuccess)

/-- A campaign is workflow-ready only when every mandatory coordinate is satisfied; no coordinate can compensate
for another. -/
@[gaimua_req "GM-GDR-001"]
theorem ready_conjunctive (cfg : Config) (s : State) (h : ready cfg s = true) :
    ∀ c ∈ cfg.mandatory, ∃ d, s.coords.lookup c = some d ∧ d.isSuccess = true := by
  intro c hc
  simp only [ready, List.all_eq_true] at h
  have := h c hc
  revert this
  cases s.coords.lookup c with
  | none => simp
  | some d => simp

end GaiMua.Gdra
