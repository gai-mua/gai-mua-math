module

public import GaiMua.Req

/-!
# Non-self-authorization (Chapter 7, `[GM-PRM-027]`; S01 Vol. V, Proposition 1.3)

A transition system in which modules may only produce artifacts and only the external root principals may sign or
activate them. The invariant proved here is the content of the source proposition under its hypotheses: in every
reachable state, an artifact that is both signed and active was produced by a module and was signed and activated
by root principals, so no module makes its own output both authoritative and active.
-/

@[expose] public section

namespace GaiMua.Authority

inductive Principal where
  | root (role : Nat)
  | module (id : Nat)
  deriving DecidableEq

def Principal.isRoot : Principal → Bool
  | .root _ => true
  | .module _ => false

inductive Action where
  | produce (artifact : Nat)
  | sign (artifact : Nat)
  | activate (artifact : Nat)

structure State where
  producer : Nat → Option Principal
  signer : Nat → Option Principal
  activator : Nat → Option Principal

def State.init : State := ⟨fun _ => none, fun _ => none, fun _ => none⟩

/-- The capability table: a module may only produce; a root may only sign or activate an existing artifact. -/
def permitted (p : Principal) (s : State) : Action → Prop
  | .produce a => p.isRoot = false ∧ s.producer a = none
  | .sign a => p.isRoot = true ∧ (s.producer a).isSome
  | .activate a => p.isRoot = true ∧ (s.signer a).isSome

def apply (p : Principal) (s : State) : Action → State
  | .produce a => { s with producer := fun b => if b = a then some p else s.producer b }
  | .sign a => { s with signer := fun b => if b = a then some p else s.signer b }
  | .activate a => { s with activator := fun b => if b = a then some p else s.activator b }

inductive Reachable : State → Prop
  | init : Reachable State.init
  | step {s : State} (p : Principal) (act : Action) :
      Reachable s → permitted p s act → Reachable (apply p s act)

/-- The invariant: producers are modules, signers and activators are roots. -/
def Inv (s : State) : Prop :=
  (∀ a p, s.producer a = some p → p.isRoot = false) ∧
  (∀ a p, s.signer a = some p → p.isRoot = true) ∧
  (∀ a p, s.activator a = some p → p.isRoot = true)

theorem inv_reachable {s : State} (h : Reachable s) : Inv s := by
  induction h with
  | init =>
    exact ⟨(fun _ _ h => by simp [State.init] at h), (fun _ _ h => by simp [State.init] at h),
      (fun _ _ h => by simp [State.init] at h)⟩
  | step p act _ hp ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    cases act with
    | produce a =>
      refine ⟨fun b q hb => ?_, h2, h3⟩
      simp only [apply] at hb
      split at hb
      · cases hb; exact hp.1
      · exact h1 b q hb
    | sign a =>
      refine ⟨h1, fun b q hb => ?_, h3⟩
      simp only [apply] at hb
      split at hb
      · cases hb; exact hp.1
      · exact h2 b q hb
    | activate a =>
      refine ⟨h1, h2, fun b q hb => ?_⟩
      simp only [apply] at hb
      split at hb
      · cases hb; exact hp.1
      · exact h3 b q hb

/-- No module makes its own output both authoritative and active. -/
@[gaimua_req "GM-PRM-027"]
theorem no_self_authorization {s : State} (h : Reachable s) (a : Nat) (m : Principal)
    (hp : s.producer a = some m) :
    s.signer a ≠ some m ∧ s.activator a ≠ some m := by
  obtain ⟨h1, h2, h3⟩ := inv_reachable h
  have hm : m.isRoot = false := h1 a m hp
  refine ⟨fun hs => ?_, fun ha => ?_⟩
  · have := h2 a m hs; simp [hm] at this
  · have := h3 a m ha; simp [hm] at this

end GaiMua.Authority
