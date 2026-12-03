module

public import GaiMua.Core.Contracts.Register
public import GaiMua.Core.Artifact.Check

/-!
# Chapters 56 and 66: the contract register and the conformance claim

* `classOf` (`[GM-ALG-001]`): the class of a contract is read from the frozen register; `changeClass` refuses a
  change by a runtime flag or a producer annotation, whatever is requested (`changeClass_refused`).
* `registryAct` (`[GM-ALG-017]`): the register emits a snapshot and does not execute, verify or promote.
* `judgeConformance` (`[GM-ALG-020]`, `[GM-ALG-136]`): a conformance claim declares a status for every one of the
  126 contracts, exactly once; a contract is claimed implemented only where the register binds it to a judgment, and
  absent exactly where it carries a declared absent binding; no research-class contract is implemented
  (`judgeConformance_sound`).
* `judgeEnvelope` (`[GM-ALG-009]`, `[GM-ALG-010]`, `[GM-ALG-011]`, `[GM-ALG-016]`): the outcome envelope, its
  evidence by kind and its class tag against the register (`envelope_class_tag`).
-/

@[expose] public section

namespace GaiMua.Contracts

open Finite Check

def find? (id : String) : Option Contract := register.find? (·.id == id)

/-- The register lists ALG-001 to ALG-126 once each. -/
@[gaimua_req "GM-ALG-148"]
theorem register_ids : register.length = 126 ∧ (register.map (·.id)).Nodup := by decide +kernel

/-- The class of a contract: the frozen register's, nothing else. -/
@[gaimua_req "GM-ALG-001"]
def classOf (id : String) : Option Class := (find? id).map (·.cls)

/-- A change of class by a runtime flag or a producer annotation is refused, whatever is requested; a class
changes only by a new approved contract, which is a new edition of the register. -/
@[gaimua_req "GM-ALG-001"]
def changeClass (id : String) (via : String) (requested : String) : R Unit :=
  .error ("F-ALG-CLASS-MUTATED",
    s!"the class of {id} is {((classOf id).map Class.code).getD "undeclared"} in the frozen register; a {via} requesting {requested} cannot change it")

@[gaimua_req "GM-ALG-001"]
theorem changeClass_refused (id via req : String) : (changeClass id via req).isOk = false := rfl

/-- The register snapshots; it does not execute, verify or promote. -/
@[gaimua_req "GM-ALG-017"]
def registryAct (act : String) : R Unit :=
  if act == "snapshot" || act == "read" then .ok ()
  else .error ("F-ALG-REGISTRY-EXECUTES", s!"the contract register does not {act}; it emits a content-addressed snapshot")

@[gaimua_req "GM-ALG-017"]
theorem registryAct_ok (a : String) (h : registryAct a = .ok ()) : a = "snapshot" ∨ a = "read" := by
  unfold registryAct at h
  split at h
  · rename_i hh; simpa using hh
  · cases h

/-! ## The conformance claim -/

/-- The status a conformance claim declares for a contract. -/
def statusOk (c : Contract) (status : String) : Bool :=
  match c.implementedBy with
  | some _ => status == "implemented"
  | none => status == "absent"

def coverEvery (claims : List (String × String)) : R Unit :=
  match register.find? (fun c => (claims.lookup c.id).isNone) with
  | some c => .error ("F-DER-STATUS-UNDECLARED", s!"{c.id} ({c.title}) carries no declared status")
  | none => .ok ()

def onlyCatalogue (claims : List (String × String)) : R Unit :=
  match claims.find? (fun (i, _) => (find? i).isNone) with
  | some (i, _) => .error ("F-DER-STATUS-UNDECLARED", s!"{i} is not a contract of the frozen catalogue")
  | none => .ok ()

def noResearchImplemented (claims : List (String × String)) : R Unit :=
  match register.find? (fun c => c.cls == .research && claims.lookup c.id == some "implemented") with
  | some c => .error ("F-DER-RESEARCH-IMPLEMENTED", s!"{c.id} is a research-class contract")
  | none => .ok ()

def statusesSupported (claims : List (String × String)) : R Unit :=
  match register.find? (fun c => !statusOk c ((claims.lookup c.id).getD "")) with
  | some c => .error ("F-ALG-BINDING-OMITTED",
      s!"{c.id} is {if c.implementedBy.isSome then "bound to a judgment" else "declared absent"} in the register; the claim says {(claims.lookup c.id).getD ""}")
  | none => .ok ()

/-- `[GM-ALG-020]`, `[GM-ALG-136]`: every contract once, each with the status the register supports. -/
@[gaimua_req "GM-ALG-020" "GM-ALG-136"]
def judgeConformance (claims : List (String × String)) : R Unit :=
  need (decide (claims.map (·.1)).Nodup) "F-DER-STATUS-UNDECLARED" "a contract is declared twice" >>= fun _ =>
  coverEvery claims >>= fun _ => onlyCatalogue claims >>= fun _ => noResearchImplemented claims >>= fun _ =>
  statusesSupported claims

/-- An accepted conformance claim states, for every contract, the status the register supports. -/
@[gaimua_req "GM-ALG-020" "GM-ALG-136"]
theorem judgeConformance_sound (claims : List (String × String)) (h : judgeConformance claims = .ok ()) :
    ∀ c ∈ register, statusOk c ((claims.lookup c.id).getD "") = true := by
  intro c hc
  unfold judgeConformance at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  unfold statusesSupported at h
  split at h
  · cases h
  · rename_i hn
    have := List.find?_eq_none.mp hn c hc
    simpa using this

/-- No research-class contract is bound as implemented. -/
@[gaimua_req "GM-ALG-136"]
theorem research_unbound : ∀ c ∈ register, c.cls = .research → c.implementedBy = none := by decide +kernel

/-- The published list of contracts the implementation does not implement, with their profiles. -/
def unimplemented : List Contract := register.filter (·.implementedBy.isNone)

/-! ## The outcome envelope -/

def successShape : Shape := ⟨"SuccessOutcome", [("contract_id", .str), ("class_tag", .str),
  ("postcondition", .nonnull), ("witnesses_or_residuals", .nonnull), ("input_hash", .digest),
  ("contract_hash", .digest), ("trace", .nonemptyArr)], "F-ALG-EVIDENCE-ABSENT", "F-ALG-EVIDENCE-ABSENT"⟩

def failureShape : Shape := ⟨"FailureOutcome", [("contract_id", .str), ("class_tag", .str),
  ("violated_predicate", .str), ("last_valid_state", .nonnull)], "F-ALG-SILENT-FALLBACK", "F-ALG-SILENT-FALLBACK"⟩

def abstentionShape : Shape := ⟨"AbstentionOutcome", [("contract_id", .str), ("class_tag", .str),
  ("reason", .str), ("budget_record", .nonnull), ("open_obligation", .nonnull)],
  "F-ALG-ABSTENTION-AS-FALSE", "F-ALG-ABSTENTION-AS-FALSE"⟩

def shapeOf (kind : String) : Option Shape :=
  if kind == "Success" then some successShape
  else if kind == "Failure" then some failureShape
  else if kind == "Abstain" then some abstentionShape
  else none

def envelopeEvidence (o : Json) : Except Refusal Unit :=
  match shapeOf ((o.getStr? "kind").getD "") with
  | none => .error ⟨"F-ALG-FAILURE-EQUATED", "kind", "an outcome is a Success, a Failure or an Abstain"⟩
  | some sh => check sh o

def envelopeClass (o : Json) : Except Refusal Unit :=
  match classOf ((o.getStr? "contract_id").getD "") with
  | none => .error ⟨"F-ALG-COMPONENT-ABSENT", "contract_id", "the outcome names no contract of the frozen catalogue"⟩
  | some c =>
    if o.getStr? "class_tag" == some c.code then .ok ()
    else .error ⟨"F-ALG-CLASS-MUTATED", "class_tag", s!"the class tag of an outcome of this contract is {c.code}"⟩

/-- The envelope of an outcome: its evidence by kind, and its class tag equal to the register's class. -/
@[gaimua_req "GM-ALG-009" "GM-ALG-010" "GM-ALG-011" "GM-ALG-016"]
def judgeEnvelope (o : Json) : Except Refusal Unit := envelopeEvidence o >>= fun _ => envelopeClass o

/-- An accepted envelope carries the class tag of its contract in the frozen register. -/
@[gaimua_req "GM-ALG-016"]
theorem envelope_class_tag (o : Json) (h : judgeEnvelope o = .ok ()) :
    ∃ c, classOf ((o.getStr? "contract_id").getD "") = some c ∧ o.getStr? "class_tag" = some c.code := by
  unfold judgeEnvelope at h
  obtain ⟨_, -, h⟩ := bind_ok h
  unfold envelopeClass at h
  split at h
  · cases h
  · rename_i c hc
    split at h
    · rename_i he; exact ⟨c, hc, by simpa using he⟩
    · cases h

/-- An accepted envelope carries every field its kind requires. -/
@[gaimua_req "GM-ALG-009" "GM-ALG-010" "GM-ALG-011"]
theorem envelope_evidence (o : Json) (h : judgeEnvelope o = .ok ()) :
    ∃ sh, shapeOf ((o.getStr? "kind").getD "") = some sh ∧
      ∀ fr ∈ sh.fields, ∃ v, o.get? fr.1 = some v ∧ fr.2.holds v = true := by
  unfold judgeEnvelope at h
  obtain ⟨_, h1, -⟩ := bind_ok h
  unfold envelopeEvidence at h1
  split at h1
  · cases h1
  · rename_i sh hs
    exact ⟨sh, hs, check_sound sh o h1⟩

end GaiMua.Contracts
