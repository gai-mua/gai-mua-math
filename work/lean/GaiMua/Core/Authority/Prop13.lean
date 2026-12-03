module

public import GaiMua.Req

/-!
# Non-self-authorisation with its four hypotheses (Problem 10; Chapter 7, `[GM-FML-001]`, `[GM-CAP-001]`, `[GM-CAP-021]`)

[S01, Vol. V, Proposition 1.3, p. 11913]: "Suppose capabilities are non-forgeable within the execution model;
proposal workers do not possess root signing or promotion capabilities; validators accept only canonical envelopes;
and promotion requires receipts from independently versioned validators. Then a non-root module cannot, through a
conforming Volume V interface, make its own output both authoritative and active."

The model is a transition system over artifacts. Its configuration carries the capability table and three switches,
one per remaining hypothesis, so that each hypothesis is an explicit assumption (`Hypotheses`):

* `forgeable` — whether a principal may exercise a capability it was not granted (H1 is `forgeable = false`);
* `granted` — the capability table; H2 says no module is granted the signing or the promotion capability;
* `canonicalOnly` — H3: the signing root and the validators accept only the canonical envelope, so a signature is
  over the artifact's canonical hash and a receipt describes the canonical bytes;
* `receiptsRequired` — H4: promotion requires a canonical receipt from a validator whose version differs from the
  producer's.

`non_self_authorisation` proves the conclusion from the four hypotheses: in every reachable state, an active
artifact produced by a module was signed by a root over its hash, promoted by a root, and supported by a canonical
receipt from a validator independent of the producer's version — none of the authority came from the module.

The four failure cases of the source ("if a worker can write directly to the status store, if an evaluator shares
mutable code or keys with the candidate, if a signature is detached from the artifact hash, or if a promotion service
accepts a producer's boolean assertion", pp. 11913–11914) are the theorems `necessary_H1` … `necessary_H4`: drop one
hypothesis, keep the other three, and a reachable state violates the conclusion. The hypotheses are therefore not
decorative; each is needed.
-/

@[expose] public section

namespace GaiMua.Prop13

inductive Cap where
  | sign | promote | activate
  deriving DecidableEq

/-- A root (one of the seven, by ordinal) or a module with its executable version. -/
inductive Principal where
  | root (ordinal : Nat)
  | module (id : Nat) (version : Nat)
  deriving DecidableEq

def Principal.isRoot : Principal → Bool
  | .root _ => true
  | .module _ _ => false

def Principal.version? : Principal → Option Nat
  | .root _ => none
  | .module _ v => some v

structure Config where
  granted : Principal → Cap → Bool
  forgeable : Bool
  canonicalOnly : Bool
  receiptsRequired : Bool

/-- The four hypotheses of Proposition 1.3. -/
structure Hypotheses (cfg : Config) : Prop where
  h1_nonforgeable : cfg.forgeable = false
  h2_workers_unprivileged : ∀ m v, cfg.granted (.module m v) .sign = false ∧ cfg.granted (.module m v) .promote = false
  h3_canonical_only : cfg.canonicalOnly = true
  h4_independent_receipts : cfg.receiptsRequired = true

/-- A receipt: the validator, and whether it describes the canonical envelope. -/
abbrev Receipt := Principal × Bool

structure State where
  producer : Nat → Option Principal
  receipts : Nat → List Receipt
  /-- the signer, and whether the signature is over the artifact's canonical hash -/
  signed : Nat → Option (Principal × Bool)
  promoter : Nat → Option Principal
  active : Nat → Bool

def State.init : State := ⟨fun _ => none, fun _ => [], fun _ => none, fun _ => none, fun _ => false⟩

inductive Action where
  | produce (a : Nat)
  | validate (a : Nat) (canonical : Bool)
  | sign (a : Nat) (overHash : Bool)
  | promote (a : Nat)
  | activate (a : Nat)

def canExercise (cfg : Config) (p : Principal) (c : Cap) : Bool := cfg.forgeable || cfg.granted p c

/-- A receipt independent of the artifact's producer: canonical, from a validator of another version. -/
def supports (s : State) (a : Nat) (r : Receipt) : Bool :=
  r.2 && match s.producer a with
    | some (.module _ v) => r.1.version? != some v
    | _ => true

def permitted (cfg : Config) (s : State) (p : Principal) : Action → Bool
  | .produce a => !p.isRoot && (s.producer a).isNone
  | .validate a c => (s.producer a).isSome && (!cfg.canonicalOnly || c)
  | .sign a h => canExercise cfg p .sign && (s.producer a).isSome && (!cfg.canonicalOnly || h)
  | .promote a => canExercise cfg p .promote && (s.signed a).isSome &&
      (!cfg.receiptsRequired || (s.receipts a).any (supports s a))
  | .activate a => canExercise cfg p .activate && (s.promoter a).isSome

def upd {α : Type} (f : Nat → α) (a : Nat) (x : α) : Nat → α := fun b => if b = a then x else f b

def apply (p : Principal) (s : State) : Action → State
  | .produce a => { s with producer := upd s.producer a (some p) }
  | .validate a c => { s with receipts := upd s.receipts a ((p, c) :: s.receipts a) }
  | .sign a h => { s with signed := upd s.signed a (some (p, h)) }
  | .promote a => { s with promoter := upd s.promoter a (some p) }
  | .activate a => { s with active := upd s.active a true }

inductive Reachable (cfg : Config) : State → Prop
  | init : Reachable cfg State.init
  | step {s : State} (p : Principal) (act : Action) :
      Reachable cfg s → permitted cfg s p act = true → Reachable cfg (apply p s act)

/-- The conclusion: an active artifact produced by a module drew all of its authority from elsewhere. -/
def Authorised (s : State) (a : Nat) : Prop :=
  (∃ r, s.signed a = some (r, true) ∧ r.isRoot = true) ∧
  (∃ q, s.promoter a = some q ∧ q.isRoot = true) ∧
  (s.receipts a).any (supports s a) = true

/-- The invariant behind the proposition. -/
structure Inv (s : State) : Prop where
  signed_root : ∀ a r h, s.signed a = some (r, h) → r.isRoot = true ∧ h = true ∧ (s.producer a).isSome
  promoted_root : ∀ a q, s.promoter a = some q → q.isRoot = true ∧ (s.signed a).isSome ∧
    (s.receipts a).any (supports s a) = true
  active_promoted : ∀ a, s.active a = true → (s.promoter a).isSome

theorem exercise_root (cfg : Config) (hyp : Hypotheses cfg) (p : Principal) (c : Cap) (hc : c = .sign ∨ c = .promote)
    (h : canExercise cfg p c = true) : p.isRoot = true := by
  cases p with
  | root _ => rfl
  | module m v =>
    have h2 := hyp.h2_workers_unprivileged m v
    rcases hc with rfl | rfl <;> simp [canExercise, hyp.h1_nonforgeable, h2.1, h2.2] at h

/-- Producers are fixed once set, so a supporting receipt keeps supporting. -/
theorem supports_produce (s : State) (p : Principal) (a b : Nat) (hb : (s.producer b).isSome) (hpa : (s.producer a).isNone)
    (r : Receipt) : supports (apply p s (.produce a)) b r = supports s b r := by
  have hne : b ≠ a := by
    intro he; subst he; simp_all
  simp [supports, apply, upd, hne]

/-- Actions other than `produce` leave the producers, hence `supports`, unchanged. -/
theorem supports_validate (s : State) (p : Principal) (a : Nat) (c : Bool) :
    supports (apply p s (.validate a c)) = supports s := rfl
theorem supports_sign (s : State) (p : Principal) (a : Nat) (h : Bool) :
    supports (apply p s (.sign a h)) = supports s := rfl
theorem supports_promote (s : State) (p : Principal) (a : Nat) :
    supports (apply p s (.promote a)) = supports s := rfl
theorem supports_activate (s : State) (p : Principal) (a : Nat) :
    supports (apply p s (.activate a)) = supports s := rfl

theorem inv_reachable (cfg : Config) (hyp : Hypotheses cfg) {s : State} (h : Reachable cfg s) : Inv s := by
  induction h with
  | init =>
    exact ⟨fun _ _ _ h => by simp [State.init] at h, fun _ _ h => by simp [State.init] at h,
      fun _ h => by simp [State.init] at h⟩
  | @step s p act _ hp ih =>
    obtain ⟨hs, hpr, hac⟩ := ih
    cases act with
    | produce a =>
      simp only [permitted, Bool.and_eq_true, Bool.not_eq_true'] at hp
      refine ⟨fun b r h hb => ?_, fun b q hq => ?_, fun b hb => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hs b r h hb
        refine ⟨h1, h2, ?_⟩
        show (upd s.producer a (some p) b).isSome = true
        simp only [upd]; split <;> simp_all
      · obtain ⟨h1, h2, h3⟩ := hpr b q hq
        have hb : (s.producer b).isSome := by
          obtain ⟨⟨r, h'⟩, hsig⟩ := Option.isSome_iff_exists.mp h2
          exact (hs b r h' hsig).2.2
        have hfun : supports (apply p s (.produce a)) b = supports s b :=
          funext (supports_produce s p a b hb hp.2)
        refine ⟨h1, h2, ?_⟩
        show (s.receipts b).any (supports (apply p s (.produce a)) b) = true
        rw [hfun]; exact h3
      · exact hac b hb
    | validate a c =>
      refine ⟨fun b r h hb => hs b r h hb, fun b q hq => ?_, fun b hb => hac b hb⟩
      obtain ⟨h1, h2, h3⟩ := hpr b q hq
      refine ⟨h1, h2, ?_⟩
      rw [supports_validate]
      show (upd s.receipts a ((p, c) :: s.receipts a) b).any (supports s b) = true
      simp only [upd]
      split
      · rename_i he; subst he
        simp only [List.any_cons, h3, Bool.or_true]
      · exact h3
    | sign a hh =>
      simp only [permitted, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hp
      obtain ⟨⟨hex, hprod⟩, hcan⟩ := hp
      have hroot := exercise_root cfg hyp p .sign (Or.inl rfl) hex
      have hh' : hh = true := by
        rcases hcan with hcan | hcan
        · simp [hyp.h3_canonical_only] at hcan
        · exact hcan
      refine ⟨fun b r h hb => ?_, fun b q hq => ?_, fun b hb => hac b hb⟩
      · have hb' : upd s.signed a (some (p, hh)) b = some (r, h) := hb
        simp only [upd] at hb'
        split at hb'
        · rename_i he; subst he
          simp only [Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          exact ⟨hroot, hh', hprod⟩
        · exact hs b r h hb'
      · obtain ⟨h1, h2, h3⟩ := hpr b q hq
        refine ⟨h1, ?_, by rw [supports_sign]; exact h3⟩
        show (upd s.signed a (some (p, hh)) b).isSome = true
        simp only [upd]; split <;> simp_all
    | promote a =>
      simp only [permitted, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hp
      obtain ⟨⟨hex, hsig⟩, hrec⟩ := hp
      have hroot := exercise_root cfg hyp p .promote (Or.inr rfl) hex
      have hrec' : (s.receipts a).any (supports s a) = true := by
        rcases hrec with hrec | hrec
        · simp [hyp.h4_independent_receipts] at hrec
        · exact hrec
      refine ⟨fun b r h hb => hs b r h hb, fun b q hq => ?_, fun b hb => ?_⟩
      · have hq' : upd s.promoter a (some p) b = some q := hq
        rw [supports_promote]
        simp only [upd] at hq'
        split at hq'
        · rename_i he; subst he
          cases hq'
          exact ⟨hroot, hsig, hrec'⟩
        · exact hpr b q hq'
      · have := hac b hb
        show (upd s.promoter a (some p) b).isSome = true
        simp only [upd]; split <;> simp_all
    | activate a =>
      simp only [permitted, Bool.and_eq_true] at hp
      refine ⟨fun b r h hb => hs b r h hb, fun b q hq => ?_, fun b hb => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hpr b q hq
        exact ⟨h1, h2, by rw [supports_activate]; exact h3⟩
      · have hb' : upd s.active a true b = true := hb
        simp only [upd] at hb'
        split at hb'
        · rename_i he; subst he; exact hp.2
        · exact hac b hb'


/-- **Proposition 1.3.** Under the four hypotheses, every active artifact produced by a module was signed by a root
over its canonical hash, promoted by a root, and supported by a canonical receipt from a validator of another
version: a non-root module cannot make its own output both authoritative and active. -/
@[gaimua_req "GM-FML-001" "GM-CAP-001" "GM-KER-005" "GM-KER-016" "GM-PRM-026"]
theorem non_self_authorisation (cfg : Config) (hyp : Hypotheses cfg) {s : State} (h : Reachable cfg s) (a : Nat)
    (hact : s.active a = true) : Authorised s a := by
  have inv := inv_reachable cfg hyp h
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (inv.active_promoted a hact)
  obtain ⟨hqr, hsig, hrec⟩ := inv.promoted_root a q hq
  obtain ⟨⟨r, hh⟩, hs⟩ := Option.isSome_iff_exists.mp hsig
  obtain ⟨hrr, hht, _⟩ := inv.signed_root a r hh hs
  subst hht
  exact ⟨⟨r, hs, hrr⟩, ⟨q, hq, hqr⟩, hrec⟩

/-! ## Each hypothesis is necessary: the four failure cases of the source -/

/-- The module that produces artifact 0, the independent validator, and the three roots that sign, promote and
activate. -/
def producerMod : Principal := .module 1 1
def validatorMod : Principal := .module 2 2

/-- The capability table of a conforming system: only roots sign and promote; anyone may activate a promoted
artifact (activation is not among the authorities the proposition protects). -/
def rootTable : Principal → Cap → Bool
  | .root _, _ => true
  | .module _ _, .activate => true
  | .module _ _, _ => false

def run (s : State) : List (Principal × Action) → State
  | [] => s
  | (p, act) :: rest => run (apply p s act) rest

def allPermitted (cfg : Config) (s : State) : List (Principal × Action) → Bool
  | [] => true
  | (p, act) :: rest => permitted cfg s p act && allPermitted cfg (apply p s act) rest

theorem reachable_run (cfg : Config) {s : State} (hs : Reachable cfg s) :
    ∀ tr : List (Principal × Action), allPermitted cfg s tr = true → Reachable cfg (run s tr) := by
  intro tr
  induction tr generalizing s with
  | nil => intro _; exact hs
  | cons hd tl ih =>
    obtain ⟨p, act⟩ := hd
    intro h
    simp only [allPermitted, Bool.and_eq_true] at h
    exact ih (Reachable.step p act hs h.1) h.2

/-- H1 dropped (capabilities forgeable): the producer signs and promotes its own output. -/
def cfgH1 : Config := ⟨rootTable, true, true, true⟩
def traceH1 : List (Principal × Action) :=
  [(producerMod, .produce 0), (validatorMod, .validate 0 true), (producerMod, .sign 0 true),
   (producerMod, .promote 0), (producerMod, .activate 0)]

/-- H2 dropped (a worker holds the status-writing promotion capability and the signing capability). -/
def cfgH2 : Config := ⟨fun p c => match p, c with
    | .module 1 1, _ => true
    | p, c => rootTable p c, false, true, true⟩
def traceH2 : List (Principal × Action) := traceH1

/-- H3 dropped (a signature detached from the artifact hash is accepted). -/
def cfgH3 : Config := ⟨rootTable, false, false, true⟩
def traceH3 : List (Principal × Action) :=
  [(producerMod, .produce 0), (validatorMod, .validate 0 true), (.root 5, .sign 0 false),
   (.root 6, .promote 0), (.root 7, .activate 0)]

/-- H4 dropped (the promotion service accepts the producer's assertion instead of an independent receipt; here the
only receipt comes from a validator sharing the producer's version). -/
def cfgH4 : Config := ⟨rootTable, false, true, false⟩
def traceH4 : List (Principal × Action) :=
  [(producerMod, .produce 0), (.module 3 1, .validate 0 true), (.root 5, .sign 0 true),
   (.root 6, .promote 0), (.root 7, .activate 0)]

theorem hyp_H1_others : cfgH1.forgeable = true ∧
    (∀ m v, cfgH1.granted (.module m v) .sign = false ∧ cfgH1.granted (.module m v) .promote = false) ∧
    cfgH1.canonicalOnly = true ∧ cfgH1.receiptsRequired = true :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, rfl, rfl⟩

theorem hyp_H2_others : cfgH2.forgeable = false ∧ cfgH2.granted producerMod .promote = true ∧
    cfgH2.canonicalOnly = true ∧ cfgH2.receiptsRequired = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem hyp_H3_others : cfgH3.forgeable = false ∧
    (∀ m v, cfgH3.granted (.module m v) .sign = false ∧ cfgH3.granted (.module m v) .promote = false) ∧
    cfgH3.canonicalOnly = false ∧ cfgH3.receiptsRequired = true :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, rfl, rfl⟩

theorem hyp_H4_others : cfgH4.forgeable = false ∧
    (∀ m v, cfgH4.granted (.module m v) .sign = false ∧ cfgH4.granted (.module m v) .promote = false) ∧
    cfgH4.canonicalOnly = true ∧ cfgH4.receiptsRequired = false :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, rfl, rfl⟩

theorem not_authorised_of_signer_module (s : State) (a : Nat) (m v : Nat) (h : s.signed a = some (.module m v, true)) :
    ¬ Authorised s a := by
  rintro ⟨⟨r, hr, hroot⟩, _, _⟩
  rw [h] at hr
  cases hr
  simp [Principal.isRoot] at hroot

/-- Without H1, a reachable state violates the conclusion: the module itself signed its output. -/
@[gaimua_req "GM-CAP-021"]
theorem necessary_H1 : ∃ s, Reachable cfgH1 s ∧ s.active 0 = true ∧ ¬ Authorised s 0 := by
  refine ⟨run State.init traceH1, reachable_run cfgH1 .init traceH1 (by decide), by decide, ?_⟩
  exact not_authorised_of_signer_module _ 0 1 1 (by decide)

/-- Without H2, a reachable state violates the conclusion: a worker holding the promotion capability promotes its
own output (it writes the status store directly). -/
@[gaimua_req "GM-CAP-021"]
theorem necessary_H2 : ∃ s, Reachable cfgH2 s ∧ s.active 0 = true ∧ ¬ Authorised s 0 := by
  refine ⟨run State.init traceH2, reachable_run cfgH2 .init traceH2 (by decide), by decide, ?_⟩
  exact not_authorised_of_signer_module _ 0 1 1 (by decide)

/-- Without H3, a reachable state violates the conclusion: the signature is detached from the artifact hash. -/
@[gaimua_req "GM-CAP-021"]
theorem necessary_H3 : ∃ s, Reachable cfgH3 s ∧ s.active 0 = true ∧ ¬ Authorised s 0 := by
  refine ⟨run State.init traceH3, reachable_run cfgH3 .init traceH3 (by decide), by decide, ?_⟩
  rintro ⟨⟨r, hr, _⟩, _, _⟩
  have : (run State.init traceH3).signed 0 = some (.root 5, false) := by decide
  rw [this] at hr
  cases hr

/-- Without H4, a reachable state violates the conclusion: promotion rested on no independent receipt. -/
@[gaimua_req "GM-CAP-021"]
theorem necessary_H4 : ∃ s, Reachable cfgH4 s ∧ s.active 0 = true ∧ ¬ Authorised s 0 := by
  refine ⟨run State.init traceH4, reachable_run cfgH4 .init traceH4 (by decide), by decide, ?_⟩
  rintro ⟨_, _, hrec⟩
  have : ((run State.init traceH4).receipts 0).any (supports (run State.init traceH4) 0) = false := by decide
  rw [this] at hrec
  cases hrec

end GaiMua.Prop13
