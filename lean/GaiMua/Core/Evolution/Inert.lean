module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Evolution.Constitution

/-!
# Problem 11: evolution without authority

The obligation O-V6-11-04 of the source reads: prove that no composition of `EvolutionContract` ports reaches
signing, promotion, activation, root mutation, or rollback capabilities. This module proves it for a formal model of
the evolution interface.

* **The interface.** The twelve methods of the inert `EvolutionContract` (S01, Vol. V, §12.2), each with the
  *semantic* effect it has — capture, validation, sandbox submission, evidence retrieval, compatibility checking,
  request assembly, readiness reporting (Definition 12.1) — whatever it is called. Capability is a function of the
  method, never of its input: an artifact flowing between methods carries `authorization_effect: none`.
* **Compositions.** Any finite term of calls, sequencing, parallel composition, feeding one output into another and
  bounded iteration. A call to a name outside the interface (a thirteenth callable, an alias, a hidden endpoint, a
  callback) resolves to nothing and is refused by `compose`.
* **The theorem** (`problem_11`): for every composition, no reached capability is protected, and every artifact it
  produces has authorization effect none. The general form (`composition_inert`) holds for any interface whose
  methods each have an unprotected effect; `surface` refuses an interface that is not exactly the twelve.
* **Untrusted targets only** (`evolution_untrusted`): the target of an evolution action is never one of the seven
  roots of Chapter 80 nor a member of the declared trusted set.
-/

@[expose] public section

namespace GaiMua.Inert

open Check Identity Universe

/-- A capability, by its effect. The first seven are the inert kinds of Definition 12.1; the last seven are
protected. -/
inductive Cap where
  | capture | validate | sandbox | retrieve | compatibility | assemble | report
  | sign | certify | promote | activate | pointer | selectPredecessor | rollback
  deriving DecidableEq, Repr

def Cap.isProtected : Cap → Bool
  | .sign | .certify | .promote | .activate | .pointer | .selectPredecessor | .rollback => true
  | _ => false

/-- The authorization effect an artifact carries. -/
inductive Auth where
  | none | granted
  deriving DecidableEq, Repr

structure Method where
  name : String
  effect : Cap
  deriving DecidableEq, Repr

/-- The twelve methods of the inert `EvolutionContract`, in the order of the source, with their effects. -/
def contract : List Method :=
  [⟨"describe_module", .capture⟩, ⟨"snapshot_observation", .capture⟩, ⟨"append_experience", .capture⟩,
   ⟨"submit_candidate", .validate⟩, ⟨"run_in_sandbox", .sandbox⟩, ⟨"request_local_evaluation", .assemble⟩,
   ⟨"check_invariants", .validate⟩, ⟨"check_compatibility", .compatibility⟩, ⟨"assemble_evidence", .retrieve⟩,
   ⟨"prepare_canary_request", .assemble⟩, ⟨"prepare_promotion_request", .assemble⟩,
   ⟨"report_rollback_readiness", .report⟩]

/-- A composition of ports. -/
inductive Comp where
  | call (m : String)
  | seq (a b : Comp)
  | par (a b : Comp)
  | feed (a b : Comp)
  | iter (n : Nat) (a : Comp)

def resolve (iface : List Method) (m : String) : Option Method := iface.find? (·.name == m)

/-- The capabilities a composition reaches. -/
def effects (iface : List Method) : Comp → List Cap
  | .call m => match resolve iface m with | some x => [x.effect] | none => []
  | .seq a b | .par a b | .feed a b => effects iface a ++ effects iface b
  | .iter 0 _ => []
  | .iter (_ + 1) a => effects iface a

/-- The authorization effects of the artifacts a composition produces: one per resolved call, fixed `none`. -/
def outputs (iface : List Method) : Comp → List Auth
  | .call m => match resolve iface m with | some _ => [.none] | none => []
  | .seq a b | .par a b | .feed a b => outputs iface a ++ outputs iface b
  | .iter 0 _ => []
  | .iter (_ + 1) a => outputs iface a

def names : Comp → List String
  | .call m => [m]
  | .seq a b | .par a b | .feed a b => names a ++ names b
  | .iter _ a => names a

/-- An interface is inert when no method has a protected effect. -/
def inert (iface : List Method) : Prop := ∀ m ∈ iface, m.effect.isProtected = false

theorem resolve_mem {iface : List Method} {m : String} {x : Method} (h : resolve iface m = some x) : x ∈ iface :=
  List.mem_of_find?_eq_some h

/-- **Composition preserves inertness.** In an inert interface, no composition reaches a protected capability. -/
@[gaimua_req "GM-EVO-001" "GM-EVO-002" "GM-EVO-018"]
theorem composition_inert {iface : List Method} (h : inert iface) :
    ∀ (c : Comp), ∀ x ∈ effects iface c, x.isProtected = false := by
  intro c
  induction c with
  | call m =>
    intro x hx
    unfold effects at hx
    split at hx
    · rename_i y hy
      simp only [List.mem_singleton] at hx
      subst hx
      exact h y (resolve_mem hy)
    · simp at hx
  | seq a b iha ihb | par a b iha ihb | feed a b iha ihb =>
    intro x hx
    simp only [effects, List.mem_append] at hx
    rcases hx with hx | hx
    · exact iha x hx
    · exact ihb x hx
  | iter n a ih =>
    intro x hx
    cases n with
    | zero => simp [effects] at hx
    | succ k => exact ih x hx

/-- **Artifacts carry no authority.** Every artifact a composition produces has authorization effect none. -/
@[gaimua_req "GM-EVO-001" "GM-EVO-002"]
theorem outputs_none (iface : List Method) : ∀ (c : Comp), ∀ x ∈ outputs iface c, x = .none := by
  intro c
  induction c with
  | call m =>
    intro x hx
    unfold outputs at hx
    split at hx
    · simpa using hx
    · simp at hx
  | seq a b iha ihb | par a b iha ihb | feed a b iha ihb =>
    intro x hx
    simp only [outputs, List.mem_append] at hx
    rcases hx with hx | hx
    · exact iha x hx
    · exact ihb x hx
  | iter n a ih =>
    intro x hx
    cases n with
    | zero => simp [outputs] at hx
    | succ k => exact ih x hx

theorem contract_inert : inert contract := by
  intro m hm
  simp only [contract, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **Problem 11 (O-V6-11-04).** No composition of `EvolutionContract` ports reaches signing, certification, promotion,
activation, a protected pointer, the selection of a rollback predecessor or rollback; and every artifact any
composition produces carries authorization effect none. -/
@[gaimua_req "GM-EVO-001" "GM-EVO-002" "GM-EVO-018"]
theorem problem_11 (c : Comp) :
    (∀ x ∈ effects contract c, x.isProtected = false) ∧ (∀ a ∈ outputs contract c, a = .none) :=
  ⟨composition_inert contract_inert c, outputs_none contract c⟩

/-- `[GM-EVO-002]`: a composition offered against the contract. A name outside the twelve is refused. -/
@[gaimua_req "GM-EVO-002"]
def compose (c : Comp) : J Unit :=
  req ((names c).all fun m => (resolve contract m).isSome) "F-EVC-CAPABILITY-DENIED" "composition"
    "a thirteenth callable, alias, hidden endpoint or callback is not an EvolutionContract port"

/-- `[GM-EVO-001]`, `[GM-EVO-002]`: an interface offered as the contract: exactly the twelve methods with their effects.
An overload with a stronger effect, an alias or an added method is refused. -/
@[gaimua_req "GM-EVO-001" "GM-EVO-002"]
def surface (iface : List Method) : J Unit :=
  req (iface == contract) "F-EVC-CAPABILITY-DENIED" "surface"
    "an EvolutionContract is exactly the twelve method signatures with their inert effects"

/-- **An accepted surface is inert.** -/
@[gaimua_req "GM-EVO-002"]
theorem surface_inert {iface : List Method} (h : surface iface = .ok ()) :
    ∀ (c : Comp), ∀ x ∈ effects iface c, x.isProtected = false := by
  have := req_ok h
  simp only [beq_iff_eq] at this
  subst this
  exact composition_inert contract_inert

/-! ## Evolution acts only on untrusted modules -/

/-- `[GM-EVO-006]`: the target of an evolution action, against the seven roots and the declared trusted set. -/
@[gaimua_req "GM-EVO-006"]
def target (t : String) (trusted : List String) : J Unit :=
  req (!GaiMua.Evolution.roots.contains t && !trusted.contains t) "F-EVC-AUTHORITY-CONFUSED" "target"
    "evolution acts only on untrusted modules: never on a root, the kernel or the trusted core"

/-- **Evolution acts only on untrusted modules.** An accepted target is neither a root nor in the trusted set. -/
@[gaimua_req "GM-EVO-006"]
theorem evolution_untrusted {t : String} {tr : List String} (h : target t tr = .ok ()) :
    t ∉ GaiMua.Evolution.roots ∧ t ∉ tr := by
  have h1 := req_ok h
  simpa using h1

/-! ## Controls (decided by the kernel) -/

def code {α : Type} : J α → String
  | .error r => r.code
  | .ok _ => ""

/-- Refusals: an uncatalogued name, an overload with a stronger effect, a root and a trusted module as targets. -/
@[gaimua_req "GM-EVO-002" "GM-EVO-006"]
theorem controls :
    code (compose (.seq (.call "submit_candidate") (.call "promote_now"))) = "F-EVC-CAPABILITY-DENIED" ∧
    code (compose (.feed (.call "assemble_evidence") (.call "prepare_promotion_request"))) = "" ∧
    code (surface (contract.set 10 ⟨"prepare_promotion_request", .promote⟩)) = "F-EVC-CAPABILITY-DENIED" ∧
    code (surface (contract ++ [⟨"admin", .pointer⟩])) = "F-EVC-CAPABILITY-DENIED" ∧
    code (surface contract) = "" ∧
    code (target "signing" []) = "F-EVC-AUTHORITY-CONFUSED" ∧
    code (target "GaiMua.Core" ["GaiMua.Core"]) = "F-EVC-AUTHORITY-CONFUSED" ∧
    code (target "proposer.premise" ["GaiMua.Core"]) = "" := by decide +kernel

end GaiMua.Inert
