module

public import GaiMua.Core.Universe.Boundary

/-!
# Chapter 53 (the clauses beyond M2): campaign execution, faces, repair and certification

* **What discharges nothing** (`[GM-GDR-003]`, `[GM-GDR-004]`, `[GM-GDR-009]`). A similarity score, repeated agreement
  or a successful rerun discharges no obligation and is recorded as what it supports (`recordSignal`); a store is
  called sheaf memory only with checked restrictions, overlap compatibility and a gluing law; a certified workflow is
  not a theorem; operational acyclicity is not coverage.
* **Workers and sections** (`[GM-GDR-007]`, `[GM-GDR-010]`–`[GM-GDR-012]`). A worker runs under the capabilities its
  assignment grants and no ambient credential; a local section's receipt is issued by another principal and kept as a
  separate record; staleness is the failure of a named predicate under the current dependency state, never elapsed time
  (`stale_iff`); a receipt binds the exact cover and section digests of its subject.
* **The face manifest** (`[GM-GDR-013]`, `[GM-GDR-014]`, `[GM-GDR-016]`). The required faces are derived from the cover
  policy — every pair, or every pair and triple, of cover members (`manifest`) — never from the receipts present; an
  absent mandatory face is a closure failure, or a partial result with its residue where the policy permits, never a
  proportion (`closure_sound`); a numeric comparison carries its unit profile.
* **Repair** (`[GM-GDR-017]`–`[GM-GDR-019]`). A repair targets a content-addressed subject and produces a successor; a
  repair chain carries a measure strictly decreasing along it with no state repeated, which bounds its length by the
  initial measure (`chain_length_le`) — the termination argument, not a retry limit; a successor that changes a sealed
  field is reauthorised, and compensation erases nothing.
* **Bundles and receipts** (`[GM-GDR-020]`–`[GM-GDR-022]`, `[GM-GDR-026]`). A bundle carries every declared field with
  proof status and authority effect fixed at none and is no certification event; an empty residual set is a checked
  empty set with its receipt; the requirement set is sealed by a policy or admission authority before verification; a
  certification receipt is revocable and replay-sensitive, with its requirements and policy epoch, and is never proof,
  promotion or publication.
-/

@[expose] public section

namespace GaiMua.Gdra.Campaign

open Check Identity Universe

/-! ## What discharges nothing -/

/-- A signal that does not discharge an obligation, recorded as what it supports. -/
@[gaimua_req "GM-GDR-003"]
def recordSignal (signal : String) (usedToDischarge : Bool) : J String := do
  req (!usedToDischarge) "F-GDR-SCORE-DISCHARGES" "obligation"
    s!"a {signal} does not discharge an obligation"
  .ok (match signal with
    | "similarity-score" => "priority-signal"
    | "repeated-agreement" => "agreement-record"
    | "successful-rerun" => "determinism-evidence"
    | _ => "observation")

@[gaimua_req "GM-GDR-004"]
def memoryClaim (restrictionsChecked compatibilityChecked lawChecked : Bool) : J Unit :=
  req (restrictionsChecked && compatibilityChecked && lawChecked) "F-GDR-SHEAF-MEMORY-CLAIMED" "memory"
    "a store is sheaf memory only with checked restriction maps, overlap compatibility and a gluing law"

@[gaimua_req "GM-GDR-004"]
def workflowAs (reading : String) : J Unit :=
  req (reading == "certified-workflow") "F-GDR-WORKFLOW-AS-PROOF" "reading" "a certified workflow is not a proved theorem"

@[gaimua_req "GM-GDR-009"]
def coverageFrom (basis : String) : J Unit :=
  req (basis == "coverage-evidence") "F-GDR-COVERAGE-FROM-GRAPH" "coverage"
    "operational acyclicity and mathematical coverage are separate; an executable graph shows no coverage"

/-! ## Workers and sections -/

@[gaimua_req "GM-GDR-007"]
def workerCapability (granted : List String) (used : String) (source : String) : J Unit :=
  req (granted.contains used && source == "assignment") "F-GDR-AMBIENT-CREDENTIAL" "capability"
    s!"a worker uses only the capabilities its assignment grants; {used} from {source} is refused"

@[gaimua_req "GM-GDR-010"]
def sectionReceipt (producer issuer : String) (sameRecord : Bool) : J Unit :=
  req (producer != issuer && !issuer.isEmpty && !sameRecord) "F-GDR-SELF-RECEIPT" "receipt"
    "a local section's receipt is issued by another principal and kept apart from the candidate"

/-- A dependency state: the facts that currently hold. -/
abbrev DepState := List String

/-- Staleness: the named predicate fails under the current dependency state. -/
@[gaimua_req "GM-GDR-011"]
def stale (predicate : List String) (current : DepState) (elapsed : Nat) : Bool :=
  let _ := elapsed
  !predicate.all current.contains

@[gaimua_req "GM-GDR-011"]
theorem stale_iff (pr : List String) (cur : DepState) (t t' : Nat) : stale pr cur t = stale pr cur t' := rfl

@[gaimua_req "GM-GDR-011"]
def markStale (predicate : List String) (current : DepState) (basis : String) : J Unit := do
  req (basis == "predicate") "F-GDR-STALENESS-BY-CLOCK" "basis" "staleness is not computed from elapsed time"
  req (stale predicate current 0) "F-GDR-STALENESS-BY-CLOCK" "predicate" "the named predicate holds: the receipt is not stale"

@[gaimua_req "GM-GDR-012"]
def acceptReceipt (receiptCover receiptSection artifactCover artifactSection : String) : J Unit :=
  req (receiptCover == artifactCover && receiptSection == artifactSection && !receiptCover.isEmpty)
    "F-GDR-RECEIPT-TRANSPLANT" "subject" "a receipt binds the exact cover and section digests of its subject"

/-! ## The face manifest -/

def pairs : List String → List (List String)
  | [] => []
  | x :: xs => xs.map ([x, ·]) ++ pairs xs

def triples : List String → List (List String)
  | [] => []
  | x :: xs => (pairs xs).map (x :: ·) ++ triples xs

/-- The required faces, from the cover policy. -/
@[gaimua_req "GM-GDR-013"]
def manifest (policy : String) (members : List String) : List (List String) :=
  match policy with
  | "pairs" => pairs members
  | "pairs-and-triples" => pairs members ++ triples members
  | _ => []

@[gaimua_req "GM-GDR-013"]
def checkManifest (policy : String) (members : List String) (claimed : List (List String)) (basis : String) : J Unit :=
  req (basis == "cover-policy" && claimed == manifest policy members) "F-GDR-MANIFEST-FROM-RECEIPTS" "manifest"
    "the required-face manifest is derived from the cover policy, not from the receipts present"

/-- Closure: every required face has a receipt; otherwise a closure failure, or a partial result with the missing faces
as its residue when the policy permits; never a proportion. -/
inductive Closure where
  | closed
  | partial_ (residue : List (List String))
  deriving DecidableEq, Repr

@[gaimua_req "GM-GDR-014"]
def closure (required present : List (List String)) (residuePermitted : Bool) (asProportion : Bool) : J Closure := do
  req (!asProportion) "F-GDR-FACE-PERCENTAGE" "report" "an absent mandatory face yields no proportion of success"
  let missing := required.filter (!present.contains ·)
  if missing.isEmpty then .ok .closed
  else if residuePermitted then .ok (.partial_ missing)
  else refuse "F-GDR-FACE-PERCENTAGE" "faces" s!"closure failure: {missing.length} mandatory faces are absent"

@[gaimua_req "GM-GDR-014"]
theorem closure_sound (rq pr : List (List String)) (rp ap : Bool) (h : closure rq pr rp ap = .ok .closed) :
    ∀ f ∈ rq, f ∈ pr := by
  unfold closure at h
  obtain ⟨_, h⟩ := req_bind_ok h
  intro f hf
  by_cases hm : (rq.filter (fun x => !pr.contains x)).isEmpty = true
  · have := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp hm) f hf
    simpa using this
  · exfalso
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hr : rp = true
    · simp [hr] at h
    · simp [hr, refuse] at h

@[gaimua_req "GM-GDR-016"]
def compareNumeric (unitLeft unitRight : Option String) : J Unit :=
  match unitLeft, unitRight with
  | some u, some v => req (u == v) "F-GDR-UNITLESS-COMPARISON" "unit" s!"{u} and {v} are not one unit profile"
  | _, _ => refuse "F-GDR-UNITLESS-COMPARISON" "unit" "a numeric comparison without its unit profile is ill-typed"

/-! ## Repair -/

@[gaimua_req "GM-GDR-017"]
def repair (subjectDigest : String) (successor : String) (editsCampaign : Bool) : J Unit :=
  req (subjectDigest.length == 64 && !successor.isEmpty && !editsCampaign) "F-GDR-REPAIR-IN-PLACE" "repair"
    "a repair targets a content-addressed subject and produces a successor; the campaign record is not edited"

/-- A repair chain: the state digests with the measure at each. -/
def decreasing : List (String × Nat) → Bool
  | [] | [_] => true
  | (_, m) :: (s, n) :: rest => n < m && decreasing ((s, n) :: rest)

@[gaimua_req "GM-GDR-018"]
def checkChain (chain : List (String × Nat)) (basis : String) : J Unit := do
  req (basis == "decreasing-measure") "F-GDR-RETRY-AS-TERMINATION" "termination"
    "a retry limit is not a termination argument; a well-founded decreasing measure is"
  req (decreasing chain && distinct (chain.map (·.1))) "F-GDR-RETRY-AS-TERMINATION" "measure"
    "the measure strictly decreases along the chain and no state recurs"

theorem decreasing_bound : ∀ (c : List (String × Nat)) (s : String) (m : Nat),
    decreasing ((s, m) :: c) = true → c.length ≤ m
  | [], _, _, _ => Nat.zero_le _
  | (t, n) :: rest, s, m, h => by
    simp only [decreasing, Bool.and_eq_true, decide_eq_true_eq] at h
    have := decreasing_bound rest t n h.2
    simp only [List.length_cons]
    omega

/-- An accepted chain has at most `m + 1` states, `m` its initial measure: it terminates. -/
@[gaimua_req "GM-GDR-018"]
theorem chain_length_le (s : String) (m : Nat) (c : List (String × Nat)) (b : String)
    (h : checkChain ((s, m) :: c) b = .ok ()) : ((s, m) :: c).length ≤ m + 1 := by
  unfold checkChain at h
  obtain ⟨_, h⟩ := req_bind_ok h
  have h2 := req_ok h
  simp only [Bool.and_eq_true] at h2
  have := decreasing_bound c s m h2.1
  simp only [List.length_cons]
  omega

def sealedFields : List String := ["campaign-bytes", "cover", "assignments", "capabilities"]

@[gaimua_req "GM-GDR-019"]
def successorRun (changed : List String) (reauthorised : Bool) (compensationErases : Bool) : J Unit := do
  req (!changed.any sealedFields.contains || reauthorised) "F-GDR-AUTHORISATION-INHERITED" "authorisation"
    "a successor that changes a sealed field is reauthorised"
  req (!compensationErases) "F-GDR-COMPENSATION-ERASES" "compensation" "compensation does not erase the predecessor effect"

/-! ## Bundles and receipts -/

def bundleFields : List String :=
  ["cover", "sections", "face-receipts", "residuals", "requirements", "proof-status", "authority-effect"]

@[gaimua_req "GM-GDR-020"]
def checkBundle (fields : List (String × String)) (presentedAs : String) : J Unit := do
  req (bundleFields.all fun k => (fields.lookup k).isSome) "F-GDR-BUNDLE-AS-CERTIFICATION" "bundle"
    "a bundle carries every declared field"
  req (fields.lookup "proof-status" == some "none" && fields.lookup "authority-effect" == some "none")
    "F-GDR-BUNDLE-AS-CERTIFICATION" "proof-status" "a bundle's proof status and authority effect are fixed at none"
  req (presentedAs == "bundle") "F-GDR-BUNDLE-AS-CERTIFICATION" "presentation" "a bundle is not a certification event"

@[gaimua_req "GM-GDR-021"]
def residualSet (field : Option (List String)) (computationReceipt : String) : J Unit :=
  match field with
  | none => refuse "F-GDR-RESIDUAL-ABSENT" "residuals" "an empty residual set is a checked empty set, never an absent field"
  | some rs => req (!rs.isEmpty || !computationReceipt.isEmpty) "F-GDR-RESIDUAL-ABSENT" "residuals"
      "an empty residual set carries its computation receipt"

@[gaimua_req "GM-GDR-022"]
def requirementSet (sealedBy assembler : String) (sealedBeforeVerification : Bool) : J Unit :=
  req (sealedBy != assembler && ["policy-authority", "admission-authority"].contains sealedBy && sealedBeforeVerification)
    "F-GDR-SELF-REQUIREMENTS" "requirements"
    "the requirement set is sealed by a policy or admission authority before verification; the assembler does not enumerate its own"

@[gaimua_req "GM-GDR-026"]
def readCertificationReceipt (revocable replaySensitive : Bool) (requirements : List String) (epoch asWhat : String)
    (checkerRevoked : Bool) : J String := do
  req (revocable && replaySensitive && !requirements.isEmpty && !epoch.isEmpty) "F-GDR-RECEIPT-ABBREVIATED" "receipt"
    "a certification receipt is revocable and replay-sensitive, with its requirements and policy epoch"
  req (!["proof", "promotion", "publication"].contains asWhat) "F-GDR-RECEIPT-ABBREVIATED" "display"
    s!"a certification receipt is not {asWhat}"
  .ok (if checkerRevoked then "historical; dependents stale" else "current")

end GaiMua.Gdra.Campaign
