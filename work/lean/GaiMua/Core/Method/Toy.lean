module

public import GaiMua.Core.Method.Registry

/-!
# The toy-model-first protocol (E8; `[GM-MCL-008]`, `[GM-MCL-009]`)

A campaign that transfers a skeleton to a target world begins in a **toy world** — a finite field, a function field,
a finite model — where the whole argument can be carried out: every role filled by a registered stand-in and the
assembled instance accepted by the kernel. Only then may the campaign start in the target world (`mayStart`,
`mayStart_sound`). The **transfer plan** marks every role, once, as a direct migration (the target world has an entry
with the same stand-in as the toy world), a substitute (the target world has an entry, with another stand-in) or a
gap (no entry: a role gap, and the trigger of a rising-sea event) (`transfer_roles`, `transfer_gap_iff`).

The receipt of the toy stage is the statement digest the kernel returned for the assembled toy instance
(`method.check`); the decision here checks that the stage is complete and that a receipt is recorded, and the
orchestrator obtains the receipt only from the kernel.
-/

@[expose] public section

namespace GaiMua.Method

/-- The kinds of world of the protocol. -/
inductive WorldKind where
  | finiteField
  | functionField
  | finiteModel
  | target
  deriving DecidableEq, Repr

def WorldKind.isToy : WorldKind → Bool
  | .target => false
  | _ => true

structure World where
  id : String
  kind : WorldKind
  description : String
  deriving Repr

/-- How a role migrates from the toy world to the target world. -/
inductive Migration where
  | direct
  | substitute
  | gap
  deriving DecidableEq, Repr

def Migration.tag : Migration → String
  | .direct => "direct"
  | .substitute => "substitute"
  | .gap => "gap"

def migrationOf (reg : List Entry) (d : SkeletonDecl) (toy target : String) (r : Role) : Migration :=
  match candidates reg d.id target r.name with
  | [] => .gap
  | es => if (candidates reg d.id toy r.name).any (fun t => es.any (·.standIn == t.standIn)) then .direct
          else .substitute

/-- The transfer plan of a skeleton from a toy world to a target world. -/
def transferPlan (reg : List Entry) (d : SkeletonDecl) (toy target : String) : List (String × Migration) :=
  d.roles.map fun r => (r.name, migrationOf reg d toy target r)

/-- Every role is marked, once, in order. -/
@[gaimua_req "GM-MCL-009"]
theorem transfer_roles (reg : List Entry) (d : SkeletonDecl) (toy target : String) :
    (transferPlan reg d toy target).map (·.1) = d.roleNames := by
  simp [transferPlan, SkeletonDecl.roleNames]

/-- A role is a gap of the transfer exactly when the target world has no entry for it. -/
@[gaimua_req "GM-MCL-009"]
theorem transfer_gap_iff (reg : List Entry) (d : SkeletonDecl) (toy target : String) (r : Role) :
    migrationOf reg d toy target r = .gap ↔ candidates reg d.id target r.name = [] := by
  unfold migrationOf
  cases h : candidates reg d.id target r.name with
  | nil => simp
  | cons e es =>
    simp only [reduceCtorEq, iff_false]
    split <;> simp

/-- The start of a campaign: skeleton, toy world, target world and the kernel's receipt of the toy stage. -/
structure CampaignStart where
  skeleton : String
  toyWorld : String
  target : String
  toyReceipt : String
  deriving Repr

abbrev MResult := Except (String × String)

/-- A campaign may start in its target world only after the toy stage (`[GM-MCL-008]`). -/
def mayStart (lib : List SkeletonDecl) (worlds : List World) (reg : List Entry) (c : CampaignStart) : MResult Unit :=
  match declOf lib c.skeleton with
  | none => .error ("F-MCL-SOUNDNESS-ABSENT", s!"{c.skeleton} is not a skeleton of the library")
  | some d =>
    if d.soundTheorem.isNone then .error ("F-MCL-SOUNDNESS-ABSENT", s!"{c.skeleton} is stated, not proved")
    else match worlds.find? (·.id == c.toyWorld) with
    | none => .error ("F-MCL-TOY-STAGE-MISSING", s!"{c.toyWorld} is not a declared world")
    | some w =>
      if !w.kind.isToy then .error ("F-MCL-TOY-STAGE-MISSING", s!"{c.toyWorld} is not a toy world")
      else if !complete reg d c.toyWorld then
        .error ("F-MCL-TOY-STAGE-MISSING", s!"the skeleton has gaps in the toy world {c.toyWorld}")
      else if c.toyReceipt.isEmpty then
        .error ("F-MCL-TOY-STAGE-MISSING", "the toy instance has no kernel receipt")
      else .ok ()

/-- **A campaign starts only after a complete, certified toy stage.** -/
@[gaimua_req "GM-MCL-008"]
theorem mayStart_sound (lib : List SkeletonDecl) (worlds : List World) (reg : List Entry) (c : CampaignStart)
    (h : mayStart lib worlds reg c = .ok ()) :
    ∃ d w, declOf lib c.skeleton = some d ∧ d.soundTheorem.isSome ∧ worlds.find? (·.id == c.toyWorld) = some w ∧
      w.kind.isToy = true ∧ complete reg d c.toyWorld = true ∧ c.toyReceipt ≠ "" := by
  unfold mayStart at h
  split at h
  · cases h
  · rename_i d hd
    split at h
    · cases h
    · rename_i hs
      split at h
      · cases h
      · rename_i w hw
        split at h
        · cases h
        · rename_i ht
          split at h
          · cases h
          · rename_i hc
            split at h
            · cases h
            · rename_i hr
              refine ⟨d, w, hd, ?_, hw, ?_, ?_, ?_⟩
              · revert hs; cases d.soundTheorem <;> simp
              · simpa using ht
              · simpa using hc
              · simpa [String.isEmpty] using hr

end GaiMua.Method
