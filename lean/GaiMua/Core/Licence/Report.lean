module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Status.Basic

/-!
# Chapter 37: the report pipeline

* **Mixed statements** (`[GM-TOP-185]`). A statement with a proved and an inferential component is split into parts
  graded separately (`split`).
* **Licence at the minimum** (`[GM-TOP-191]`). The grade is the meet of the artefact statuses of the support
  (`Status.compose`), never above any of them (`licenceAt_le`); the maximum or the intended status is refused.
* **Evidence by unit kind** (`[GM-TOP-193]`). A unit passes only by the evidence its own rule names; the presence of a
  document is no verdict (`passUnit`).
* **The register** (`[GM-TOP-194]`, `[GM-TOP-195]`). A sentence presented as a result is in the licence register with its
  support, ceiling and cap (`emit`), and a required rider is in the sentence itself (`riderIn`).
* **Numbered statements** (`[GM-TOP-203]`). A numbered statement of the topos-native work is consumed at its printed
  status and grade, under its hypotheses (`consume`).
* **The twelve overclaims** (`[GM-TOP-213]`). Each overclaim of §37.9 is refused with the wording its row permits
  (`screen`).
-/

@[expose] public section

namespace GaiMua.Licence.Report

open Check Identity Universe

/-! ## Mixed statements -/

structure Part' where
  text : String
  kind : String
  grade : String
  deriving DecidableEq, Repr

/-- `[GM-TOP-185]`: one grade for a statement whose parts are of different kinds is refused; split, each part keeps its
own grade. -/
@[gaimua_req "GM-TOP-185"]
def split (parts : List Part') (oneGrade : Option String) : J (List Part') := do
  let kinds := (parts.map (·.kind)).eraseDups
  req (oneGrade.isNone || kinds.length ≤ 1) "F-LIC-MIXED-UNSPLIT" "grade"
    "the statement combines a proved and an inferential component; split it and grade each part"
  req (parts.all fun p => p.kind != "inference" || p.grade != "theorem") "F-LIC-MIXED-UNSPLIT" "grade"
    "the grade of the proved component is not carried onto the inference"
  pure parts

/-! ## Licence at the minimum artefact status -/

/-- `[GM-TOP-191]`. -/
@[gaimua_req "GM-TOP-191"]
def licenceAt (support : List Status) (rule : String) : J Status := do
  req (rule == "minimum") "F-LIC-MAXIMUM-STATUS" "rule"
    s!"the licence is evaluated at the minimum artefact status over the support, not the {rule}"
  pure (Status.compose support)

@[gaimua_req "GM-TOP-191"]
theorem licenceAt_le {s : List Status} {r : String} {g : Status} (h : licenceAt s r = .ok g) : ∀ p ∈ s, g ≤ p := by
  unfold licenceAt at h
  obtain ⟨_, h⟩ := req_bind_ok h
  cases h
  exact Status.compose_le s

/-! ## Evidence by unit kind -/

def evidenceRule : String → Option String
  | "theorem" => some "kernel_receipt"
  | "test" => some "passing_run"
  | "figure" => some "logic_gate"
  | "clause" => some "traceability_row"
  | "document" => some "review_record"
  | _ => none

/-- `[GM-TOP-193]`. -/
@[gaimua_req "GM-TOP-193"]
def passUnit (kind evidence : String) : J Unit :=
  match evidenceRule kind with
  | none => refuse "F-LIC-EXISTENCE-AS-PASS" "kind" s!"{kind} is not a unit kind of the register"
  | some e => req (evidence == e) "F-LIC-EXISTENCE-AS-PASS" "evidence"
      s!"a {kind} passes by its {e}; {evidence} is not that evidence"

/-! ## The register and riders -/

structure Registered where
  sentence : String
  support : List String
  ceiling : String
  cap : String
  rider : Option String
  deriving DecidableEq, Repr

/-- `[GM-TOP-194]`. -/
@[gaimua_req "GM-TOP-194"]
def emit (register : List Registered) (sentence : String) : J Registered :=
  match register.find? (·.sentence == sentence) with
  | some r => if r.support.isEmpty || r.ceiling.isEmpty || r.cap.isEmpty then
      refuse "F-LIC-UNREGISTERED-SENTENCE" "register" "a registered sentence carries its support, ceiling and cap"
    else .ok r
  | none => refuse "F-LIC-UNREGISTERED-SENTENCE" "sentence" "the sentence is not in the licence register"

@[gaimua_req "GM-TOP-194"]
theorem emit_registered {reg : List Registered} {s : String} {r : Registered} (h : emit reg s = .ok r) :
    r ∈ reg ∧ r.sentence = s := by
  unfold emit at h
  split at h
  · rename_i r' hf
    split at h
    · simp [refuse] at h
    · cases h
      exact ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
  · simp [refuse] at h

/-- `[GM-TOP-195]`. -/
@[gaimua_req "GM-TOP-195"]
def riderIn (r : Registered) (printed : String) : J Unit :=
  match r.rider with
  | none => .ok ()
  | some rider => req ((printed.splitOn rider).length > 1) "F-LIC-RIDER-ELSEWHERE" "rider"
      s!"the rider \"{rider}\" is printed in the licensed sentence itself"

/-! ## Numbered statements -/

def gradeRank : String → Nat
  | "metaphor" => 0
  | "analogy" => 1
  | "wager" => 2
  | "conditional" => 3
  | "theorem" => 4
  | _ => 0

structure Numbered where
  number : String
  status : String
  grade : String
  hypotheses : List String
  locator : String
  deriving DecidableEq, Repr

/-- `[GM-TOP-203]`. -/
@[gaimua_req "GM-TOP-203"]
def consume (n : Numbered) (citedGrade : String) (available : List String) : J Unit := do
  req (!n.locator.isEmpty) "F-LIC-CODE-MISASSIGNED" "locator" s!"statement {n.number} is cited with its locator"
  req (decide (gradeRank citedGrade ≤ gradeRank n.grade)) "F-LIC-CODE-MISASSIGNED" "grade"
    s!"statement {n.number} is printed at {n.grade}; it is not cited as {citedGrade}"
  req (n.hypotheses.all available.contains) "F-LIC-CODE-MISASSIGNED" "hypotheses"
    s!"statement {n.number} applies under its hypotheses {n.hypotheses}"

/-! ## The twelve overclaims -/

/-- §37.9: the subject of each overclaim and the wording its row permits. -/
def overclaims : List (String × String) := [
  ("transformer-is-topos-computation", "an unvalidated structural augmentation with proved local specialisations and no proved global subsumption"),
  ("relu-is-lawvere-tierney", "ReLU is a nucleus on the extended-real frame; a Lawvere–Tierney topology arises only through the localic correspondence"),
  ("activations-are-subtoposes", "the fixed-point frame presents a sublocale; LayerNorm and sliding max-pooling are not idempotent"),
  ("attention-discards-coequaliser", "a coend is not a fraction; a generic weighted row does not factor through the identity coend"),
  ("objectives-are-one-descent-theorem", "the objectives share a reconstruction template only"),
  ("hallucination-is-h1", "a class needs a site, a sheaf and a datum; a false answer can occur with trivial cohomology"),
  ("section-conjecture-grounds-claims", "an analogy at metaphor grade"),
  ("left-exactness-prevents-forgetting", "finite-limit preservation is not retention of behaviour"),
  ("gerbes-measure-ambiguity", "vanishing of the class gives neutrality, not uniqueness or a preferred object"),
  ("growth-bounds-capability", "the capability link is a design wager"),
  ("iut-transplanted", "the engineering quantities are defined independently and survive the removal of that vocabulary"),
  ("experts-are-local-topoi", "experts need registered links, scopes, joint epimorphy and a shared output object")]

/-- `[GM-TOP-213]`: an overclaim is refused, and the permitted wording is returned. -/
@[gaimua_req "GM-TOP-213"]
def screen (subject : String) (asserted : String) : J Unit :=
  match overclaims.lookup subject with
  | some permitted => req (asserted == permitted) "F-LIC-OVERCLAIM" subject
      s!"the overclaim is refused; what may be said: {permitted}"
  | none => .ok ()

@[gaimua_req "GM-TOP-213"]
theorem overclaims_twelve : overclaims.length = 12 := rfl

end GaiMua.Licence.Report
