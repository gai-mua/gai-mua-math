module

public import GaiMua.Core.Method.Library
public import GaiMua.Core.Bytes.Json
public import GaiMua.Core.Discovery.RisingSea

/-!
# The role-substitute registry, role gaps and plans (E1; `[GM-MCL-004]`–`[GM-MCL-006]`)

Substitute search looks up, for every role of a skeleton, a stand-in in the target world. Every correspondence it
may use is an **entry** of the registry — world, skeleton, role, stand-in, certificate kind, preservation profile,
source — and nothing about worlds is written in the search code (`[GM-MCL-004]`): function field ↔ number field,
finite field ↔ ℚ, combinatorics ↔ algebra are entries. An entry's certificate is a Lean term, which the kernel
checks when an instance is assembled (`method.check`); an entry is admitted to the registry only when it is well
formed (`entryOk`): its skeleton is in the library, its role is a role of that skeleton, its certificate kind is one
the role admits, and none of its fields is empty.

A **world binding** gives, for one world and one skeleton, the Lean term of the skeleton in that world and of the
instance to be certified; the entries of that world give the certificates, role by role.

A **plan** assigns to every role of the skeleton either a registered entry of the target world or a **role gap**
(`plan`, `plan_covers`): the role, its interface and requirement, the world. No role is skipped: the roles of the
plan are exactly the roles of the skeleton, in order (`plan_roles`), and a role is a gap exactly when the world has no
entry for it (`gap_iff`). A gap is a typed obstruction and the trigger of a rising-sea event (`RoleGap.trigger`,
`[GM-MCL-005]`): its manifest carries every semantic field the event's first freeze requires
(`trigger_complete`).
-/

@[expose] public section

namespace GaiMua.Method

/-- A registry entry: a stand-in for one role of one skeleton in one world. -/
structure Entry where
  world : String
  skeleton : String
  role : String
  standIn : String
  kind : CertKind
  /-- the certificate as a Lean term (for `literature`, the key of the literature input) -/
  certificate : String
  /-- the preservation profile of the correspondence (Chapter 23): what the stand-in keeps of the role -/
  profile : List String
  source : String
  deriving Repr

/-- A world binding: the skeleton and the instance, as Lean terms, in one world. -/
structure Binding where
  world : String
  skeleton : String
  skeletonTerm : String
  instanceTerm : String
  source : String
  deriving Repr

def nonEmpty (s : String) : Bool := !s.isEmpty

/-- The declaration of a skeleton, by identifier. -/
def declOf (lib : List SkeletonDecl) (id : String) : Option SkeletonDecl := lib.find? (·.id == id)

/-- An entry is well formed against the library (`[GM-MCL-004]`). -/
def entryOk (lib : List SkeletonDecl) (e : Entry) : Bool :=
  nonEmpty e.world && nonEmpty e.standIn && nonEmpty e.certificate && nonEmpty e.source && !e.profile.isEmpty &&
    match declOf lib e.skeleton with
    | none => false
    | some d => d.roles.any fun r => r.name == e.role && r.kinds.contains e.kind

def bindingOk (lib : List SkeletonDecl) (b : Binding) : Bool :=
  nonEmpty b.world && nonEmpty b.skeletonTerm && nonEmpty b.instanceTerm && nonEmpty b.source &&
    match declOf lib b.skeleton with
    | none => false
    | some d => d.soundTheorem.isSome

/-- A typed role gap: the role that has no stand-in in the world. -/
structure RoleGap where
  skeleton : String
  world : String
  role : String
  interface : String
  requirement : String
  kinds : List CertKind
  deriving Repr, DecidableEq

/-- The entries of a world for one role of one skeleton. -/
def candidates (reg : List Entry) (sk world role : String) : List Entry :=
  reg.filter fun e => e.world == world && e.skeleton == sk && e.role == role

def RoleGap.of (d : SkeletonDecl) (world : String) (r : Role) : RoleGap :=
  ⟨d.id, world, r.name, r.interface, r.requirement, r.kinds⟩

/-- The plan of a skeleton in a world: for every role, its first registered entry, or a gap. -/
def plan (reg : List Entry) (d : SkeletonDecl) (world : String) : List (String × Except RoleGap Entry) :=
  d.roles.map fun r =>
    match candidates reg d.id world r.name with
    | e :: _ => (r.name, .ok e)
    | [] => (r.name, .error (RoleGap.of d world r))

/-- The gaps of a plan. -/
def gaps (reg : List Entry) (d : SkeletonDecl) (world : String) : List RoleGap :=
  (plan reg d world).filterMap fun
    | (_, .error g) => some g
    | _ => none

/-- A plan is complete when it has no gap. -/
def complete (reg : List Entry) (d : SkeletonDecl) (world : String) : Bool := (gaps reg d world).isEmpty

/-- **No role is skipped.** The plan names exactly the roles of the skeleton, in order (`[GM-MCL-005]`). -/
@[gaimua_req "GM-MCL-005"]
theorem plan_roles (reg : List Entry) (d : SkeletonDecl) (w : String) :
    (plan reg d w).map (·.1) = d.roleNames := by
  simp only [plan, SkeletonDecl.roleNames, List.map_map]
  congr 1
  funext r
  simp only [Function.comp]
  split <;> rfl

/-- **A role is a gap exactly when the world has no entry for it.** -/
@[gaimua_req "GM-MCL-004" "GM-MCL-005"]
theorem gap_iff (reg : List Entry) (d : SkeletonDecl) (w : String) (r : Role) (hr : r ∈ d.roles) :
    RoleGap.of d w r ∈ gaps reg d w ↔ candidates reg d.id w r.name = [] := by
  constructor
  · intro h
    simp only [gaps, plan, List.mem_filterMap, List.mem_map] at h
    obtain ⟨_, ⟨r', hr', rfl⟩, hg⟩ := h
    revert hg
    cases hc : candidates reg d.id w r'.name with
    | cons e es => intro hg; simp at hg
    | nil =>
      intro hg
      simp only [Option.some.injEq] at hg
      have : r'.name = r.name := by
        have := congrArg RoleGap.role hg
        simpa [RoleGap.of] using this
      rw [← this]
      exact hc
  · intro h
    simp only [gaps, plan, List.mem_filterMap, List.mem_map]
    refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
    rw [h]

/-- Every planned entry is a registered entry of the target world, for that role and skeleton (`[GM-MCL-006]`). -/
@[gaimua_req "GM-MCL-006"]
theorem plan_entries (reg : List Entry) (d : SkeletonDecl) (w : String) (name : String) (e : Entry)
    (h : (name, Except.ok e) ∈ plan reg d w) : e ∈ reg ∧ e.world = w ∧ e.skeleton = d.id ∧ e.role = name := by
  simp only [plan, List.mem_map] at h
  obtain ⟨r, _, hr⟩ := h
  revert hr
  cases hc : candidates reg d.id w r.name with
  | nil => intro hr; simp at hr
  | cons e' es =>
    intro hr
    simp only [Prod.mk.injEq, Except.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hm : e' ∈ candidates reg d.id w r.name := by rw [hc]; exact List.mem_cons_self
    simp only [candidates, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hm
    exact ⟨hm.1, hm.2.1.1, hm.2.1.2, hm.2.2⟩

/-! ## The gap as the trigger of a rising-sea event -/

/-- The manifest of the rising-sea event a gap triggers: construct a certified stand-in for the role in the world,
under the protected invariants of the skeleton. -/
def RoleGap.trigger (g : RoleGap) : Json :=
  let s := Json.str
  let arr (xs : List String) := Json.arr (xs.map Json.str)
  .obj [
    ("objective_ref", s s!"stand-in for role {g.role} of skeleton {g.skeleton} in world {g.world}"),
    ("initial_subjects", arr [g.skeleton, g.world, g.role]),
    ("baseline_target_and_hypotheses", s g.requirement),
    ("protected_invariants", arr ["the soundness metatheorem of the skeleton", s!"the interface: {g.interface}"]),
    ("permitted_change_classes", arr ["extend the world", "add a registry entry with a kernel-checked certificate"]),
    ("forbidden_change_classes", arr ["weaken the requirement of the role", "drop the role", "change the conclusion"]),
    ("progress_measure_ref", s "number of roles of the skeleton without a certified stand-in in the world"),
    ("fixed_point_obligation_set_ref", s s!"a registry entry for {g.role} whose certificate the kernel accepts"),
    ("authority_map_ref", s "authority effect NONE"),
    ("stop_conditions", arr ["a certified stand-in is registered", "the budget is exhausted"]),
    ("maximum_generations", .int 1),
    ("frozen_predicates", arr [g.requirement]),
    ("equality_profile", s "exact"),
    ("equality_order", arr ["exact"]),
    ("primitive_vocabulary", arr (g.kinds.map CertKind.tag)),
    ("semantic_identity_projection", arr ["objective_ref", "initial_subjects", "frozen_predicates"])]

/-- **The trigger is admissible.** The manifest of a gap carries every semantic field the first freeze of a
rising-sea event requires, and its semantic projection names no operational field (`[GM-MCL-005]`). -/
@[gaimua_req "GM-MCL-005"]
theorem trigger_complete (g : RoleGap) :
    RisingSea.semanticFields.all (fun k => (g.trigger.get? k).isSome) = true ∧
      (RisingSea.strs g.trigger "semantic_identity_projection").all (!RisingSea.operationalFields.contains ·) = true := by
  constructor <;> rfl

end GaiMua.Method
