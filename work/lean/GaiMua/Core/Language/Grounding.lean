module

public import GaiMua.Core.Language.Ceiling

/-!
# Chapter 51: semantic grounding, reconstruction and fidelity

* **The target is hashed and kept** (`[GM-GML-094]`, `[GM-GML-095]`, `[GM-GML-099]`). A target is a formula with its
  binders, hypotheses, quantifiers, universes, conclusion and scope; its identity is the payload identity of that
  record, taken before search. A candidate under the same identity must have the same hash (`sameTarget_sound`); a
  structural comparison names the weakening when one of the declared ones is attempted (`weakening`). A package
  carries its source closure and an acyclic typed dependency graph of referenced records.
* **Forbidden substitutions** (`[GM-GML-096]`–`[GM-GML-103]`). Admitted steps are detected by role over the dependency
  closure, through wrappers and opaque imports (`proofComplete_sound`); the closure's axioms are the requested ones;
  reconstructed premises are marked; an inverse is an explicit candidate with its obligations; a witness is checked;
  placeholder truth is detected by correspondence, closure and lineage, not by tokens; and a target is not
  discharged by an unsatisfiable hypothesis: the satisfiability of propositional hypotheses is certified by an
  assignment the checker verifies (`satisfiable_sound`).
* **Residuals, candidates, abstention** (`[GM-GML-104]`–`[GM-GML-107]`). A residual names its node, evidence, reason and
  next actions, authorises none of them, and persists until an explicit record closes, splits or corrects it
  (`successor_sound`); candidates are kept apart; abstention is a successful terminal.
* **Minimisation and compatibility** (`[GM-GML-108]`–`[GM-GML-113]`). The four kinds of minimisation are named;
  independence never follows from absence; a minimised trace sits beside its receipt; compatibility is directional,
  profile-versioned and dimension-scoped; profiles are immutable; migrations are explicit contracts.
* **Fidelity and validation** (`[GM-GML-114]`–`[GM-GML-119]`). The five coordinates are reported and the strength is
  the weakest (`strength_le`); a record of an assertion does not establish it; foundations are not erased; roots keep
  to their authority; validation is reported layer by layer; no step launders status; producer attachments carry no
  authorisation.
-/

@[expose] public section

namespace GaiMua.Language.Grounding

open Check Identity Universe

/-! ## §51.1 Targets -/

inductive Formula where
  | atom (n : Nat)
  | top
  | not (f : Formula)
  | and (a b : Formula)
  | or (a b : Formula)
  | imp (a b : Formula)
  | iff (a b : Formula)
  | all (v dom : String) (body : Formula)
  | ex (v dom : String) (body : Formula)
  | exUnique (v dom : String) (body : Formula)
  deriving DecidableEq, Repr

def Formula.toJson : Formula → Json
  | .atom n => .obj [("atom", .int n)]
  | .top => .obj [("top", .bool true)]
  | .not f => .obj [("not", f.toJson)]
  | .and a b => .obj [("and", .arr [a.toJson, b.toJson])]
  | .or a b => .obj [("or", .arr [a.toJson, b.toJson])]
  | .imp a b => .obj [("imp", .arr [a.toJson, b.toJson])]
  | .iff a b => .obj [("iff", .arr [a.toJson, b.toJson])]
  | .all v d b => .obj [("all", .arr [.str v, .str d, b.toJson])]
  | .ex v d b => .obj [("ex", .arr [.str v, .str d, b.toJson])]
  | .exUnique v d b => .obj [("ex!", .arr [.str v, .str d, b.toJson])]

/-- A target: its statement with the parts a campaign must preserve. -/
structure Target where
  statement : Formula
  binders : List String
  hypotheses : List Formula
  universes : List String
  scope : String
  deriving DecidableEq, Repr

def Target.toJson (t : Target) : Json :=
  .obj [("statement", t.statement.toJson), ("binders", .arr (t.binders.map .str)),
    ("hypotheses", .arr (t.hypotheses.map Formula.toJson)), ("universes", .arr (t.universes.map .str)),
    ("scope", .str t.scope)]

/-- The target's hash, taken before search: the payload identity of its canonical record. -/
def targetHash (t : Target) : String := payloadId "reconstruction-target" "1" t.toJson

/-- The weakenings of §51.2 recognised on the structure of the two statements. -/
def weakening (target candidate : Formula) : Option String :=
  match target, candidate with
  | .iff a b, .imp c d => if (a == c && b == d) || (a == d && b == c) then some "one-direction-of-biconditional" else none
  | .iff a b, .and _ _ => if candidate == .and (.imp a b) .top then some "one-direction-of-biconditional" else none
  | .exUnique v d b, .ex v' d' b' => if v == v' && d == d' && b == b' then some "uniqueness-to-existence" else none
  | .imp h k, .imp (.and h' _) k' => if h == h' && k == k' then some "added-hypotheses" else none
  | .all v d b, .all v' d' b' => if v == v' && b == b' && d != d' then some "object-class-restricted" else none
  | _, .top => some "tautology"
  | _, _ => none

def differentTarget : String := "the candidate is a different target and needs its own correspondence analysis"

/-- A candidate under the target's identity: the hash must match; a different statement is a different target,
named as a weakening where one is recognised. -/
@[gaimua_req "GM-GML-094" "GM-GML-099"]
def sameTarget (frozenHash : String) (target candidate : Target) : J Unit := do
  req (frozenHash == targetHash target) "F-GRD-TARGET-DRIFT" "target_hash"
    "the target was hashed before search and has changed since"
  match weakening target.statement candidate.statement with
  | some w => refuse "F-GRD-TARGET-WEAKENED" "statement" s!"{w}: a weakened target is not the target"
  | none => req (targetHash candidate == frozenHash) "F-GRD-TARGET-DRIFT" "target_hash" differentTarget

@[gaimua_req "GM-GML-094" "GM-GML-099"]
theorem sameTarget_sound (h : String) (t c : Target) (hok : sameTarget h t c = .ok ()) :
    targetHash t = h ∧ targetHash c = h ∧ weakening t.statement c.statement = none := by
  unfold sameTarget at hok
  obtain ⟨h1, hok⟩ := req_bind_ok hok
  cases hw : weakening t.statement c.statement with
  | some w => rw [hw] at hok; simp [refuse] at hok
  | none =>
    rw [hw] at hok
    have e1 : h = targetHash t := by simpa using h1
    have e2 : targetHash c = h := by simpa using req_ok hok
    exact ⟨e1.symm, e2, rfl⟩

/-- A package carries its source closure and an acyclic typed graph of referenced records. -/
@[gaimua_req "GM-GML-095"]
def checkPackage (sourceClosure : List String) (records : List (String × String)) (edges : List (String × String))
    (rank : List (String × Nat)) (embedded : Bool) : J Unit := do
  req (!sourceClosure.isEmpty && !embedded) "F-GRD-RECORDS-EMBEDDED" "records"
    "a package carries its source closure and references separately versioned records"
  req (records.all fun (_, k) => ["theory", "axiom", "statement", "derivation"].contains k) "F-GRD-RECORDS-EMBEDDED"
    "records" "records are theory, axiom, statement or derivation records"
  let r := fun n => (rank.lookup n).getD 0
  req (edges.all fun (a, b) => records.any (·.1 == a) && records.any (·.1 == b) && r b < r a) "F-GRD-RECORDS-EMBEDDED"
    "dependencies" "the dependency graph is typed and acyclic (a rank strictly decreasing along each edge)"

/-! ## §51.2 The forbidden substitutions -/

/-- A declaration of the dependency closure, with its kind. -/
structure Decl where
  name : String
  kind : String
  uses : List String
  deriving DecidableEq, Repr

/-- The declarations reachable from the roots, by `n` rounds. -/
def reachable (ds : List Decl) : Nat → List String → List String
  | 0, acc => acc
  | n + 1, acc => reachable ds n (acc ++ (ds.filter (acc.contains ·.name)).flatMap (·.uses) |>.eraseDups)

/-- The kinds that are admitted steps by role. -/
def admittedKinds : List String := ["admitted", "deferred", "opaque-untrusted", "plugin-untraced"]

def closure (ds : List Decl) (roots : List String) : List String := reachable ds (ds.length + 1) roots

/-- A candidate is proof-complete only when no admitted step is reachable from its roots, whatever wraps it. -/
@[gaimua_req "GM-GML-096"]
def proofComplete (ds : List Decl) (roots : List String) (claimedComplete : Bool) (residuals : List String) : J Unit :=
  let bad := (closure ds roots).filter fun n => (ds.find? (·.name == n)).any (admittedKinds.contains ·.kind)
  if claimedComplete then
    req bad.isEmpty "F-GRD-ADMITTED-STEP" "closure" s!"the candidate reaches admitted steps {bad} through its dependencies"
  else req (bad.all residuals.contains) "F-GRD-ADMITTED-STEP" "residuals" "an incomplete sketch stores its unproved steps as residuals"

@[gaimua_req "GM-GML-096"]
theorem proofComplete_sound (ds : List Decl) (rs : List String) (rsd : List String) (h : proofComplete ds rs true rsd = .ok ()) :
    ∀ n ∈ closure ds rs, ∀ d ∈ ds, d.name = n → d.kind ∉ admittedKinds ∨ (ds.find? (·.name == n)) ≠ some d := by
  unfold proofComplete at h
  have := req_ok h
  intro n hn d _ _
  simp only [List.isEmpty_iff, List.filter_eq_nil_iff] at this
  have h2 := this n hn
  by_cases hf : ds.find? (·.name == n) = some d
  · left; intro hk; apply h2; rw [hf]; simpa using hk
  · right; exact hf

/-- The axioms of the closure are the requested ones. -/
@[gaimua_req "GM-GML-097"]
def axiomsOk (ds : List Decl) (roots requested : List String) : J Unit :=
  let used := (closure ds roots).filter fun n => (ds.find? (·.name == n)).any (·.kind == "axiom")
  req (used.all requested.contains) "F-GRD-AXIOM-INJECTED" "axioms" s!"unrequested axioms {used.filter (!requested.contains ·)} in the closure"

@[gaimua_req "GM-GML-098"]
def premise (supplied quoted : Bool) (marked : String) (alternatives : Nat) (keptSeparate : Bool) : J Unit := do
  req (!supplied || (!quoted && marked == "reconstructed")) "F-GRD-PREMISE-CONCEALED" "premise"
    "a premise supplied by the reconstruction is marked reconstructed, never quoted"
  req (alternatives ≤ 1 || keptSeparate) "F-GRD-PREMISE-CONCEALED" "alternatives"
    "competing interpretations remain separate candidates"

@[gaimua_req "GM-GML-098"]
def omitPremise (reason : String) : J Unit :=
  refuse "F-GRD-PREMISE-CONCEALED" "premise" s!"a premise is not omitted as {reason}"

@[gaimua_req "GM-GML-100"]
def inverse (candidate : String) (obligations : List String) (basis : String) : J Unit :=
  req (!candidate.isEmpty && !obligations.isEmpty && basis == "explicit-candidate") "F-GRD-INVERSE-INFERRED" "inverse"
    s!"an inverse is an explicit candidate with its obligations, not inferred from {basis}"

@[gaimua_req "GM-GML-101"]
def witness (kind : String) (propertiesChecked : Bool) : J Unit :=
  req (kind == "constructed" && propertiesChecked) "F-GRD-WITNESS-FABRICATED" "witness"
    s!"a {kind} is not a witness until its required properties are independently checked"

/-- Placeholder truth is detected by role: the obligation discharged is the target's, the closure is clean, and the
lineage ties the validation to this target; a token list alone decides nothing. -/
@[gaimua_req "GM-GML-102"]
def placeholder (dischargedHash targetHash' : String) (closureClean : Bool) (lineageTarget : String) (method : String) :
    J Unit := do
  req (method != "token-list") "F-GRD-PLACEHOLDER-TRUTH" "method" "placeholder truth is not detected by a token list alone"
  req (dischargedHash == targetHash' && closureClean && lineageTarget == targetHash') "F-GRD-PLACEHOLDER-TRUTH" "obligation"
    "success is reported against a substituted obligation"

/-- Propositional evaluation under the set of true atoms. -/
def eval (tt : List Nat) : Formula → Bool
  | .atom n => tt.contains n
  | .top => true
  | .not f => !eval tt f
  | .and a b => eval tt a && eval tt b
  | .or a b => eval tt a || eval tt b
  | .imp a b => !eval tt a || eval tt b
  | .iff a b => eval tt a == eval tt b
  | _ => false

/-- The hypotheses bounding a target are satisfiable: the certificate is an assignment, checked here. -/
@[gaimua_req "GM-GML-103"]
def satisfiable (hyps : List Formula) (assignment : Option (List Nat)) : J Unit :=
  match assignment with
  | none => refuse "F-GRD-VACUOUS-TARGET" "satisfiability"
      "the non-emptiness and satisfiability obligations of the hypotheses remain explicit"
  | some tt => req (hyps.all (eval tt)) "F-GRD-VACUOUS-TARGET" "satisfiability"
      "the assignment does not satisfy the hypotheses"

@[gaimua_req "GM-GML-103"]
theorem satisfiable_sound (hs : List Formula) (a : Option (List Nat)) (h : satisfiable hs a = .ok ()) :
    ∃ tt, ∀ f ∈ hs, eval tt f = true := by
  cases a with
  | none => simp [satisfiable, refuse] at h
  | some tt => exact ⟨tt, fun f hf => List.all_eq_true.mp (req_ok h) f hf⟩

/-! ## §51.4 Residuals, candidates, abstention -/

structure Residual where
  id : String
  node : String
  evidence : String
  reason : String
  nextActions : List String
  deriving DecidableEq, Repr

@[gaimua_req "GM-GML-104"]
def checkResidual (r : Residual) (takenAsAuthorisation : Bool) : J Unit := do
  req (!r.node.isEmpty && !r.evidence.isEmpty && !r.reason.isEmpty && !r.nextActions.isEmpty) "F-GRD-RESIDUAL-AUTHORISES"
    "residual" "a residual names the node it blocks, the evidence, the reason and the legal next actions"
  req (!takenAsAuthorisation) "F-GRD-RESIDUAL-AUTHORISES" "next_actions" "a residual authorises none of its next actions"

/-- A successor keeps every residual, or closes, splits or corrects it by an explicit record. -/
@[gaimua_req "GM-GML-105"]
def successor (old new : List String) (records : List (String × String)) : J Unit :=
  req (old.all fun r => new.contains r || records.any fun (x, k) => x == r && ["close", "split", "correct"].contains k)
    "F-GRD-RESIDUAL-ERASED" "residuals" "a residual is not erased by reformatting, regeneration or rescoring"

/-- Every residual of the predecessor persists in the successor or is closed, split or corrected by a record. -/
@[gaimua_req "GM-GML-105"]
theorem successor_sound (o n : List String) (rs : List (String × String)) (h : successor o n rs = .ok ()) :
    ∀ r ∈ o, r ∈ n ∨ ∃ k, (r, k) ∈ rs ∧ k ∈ ["close", "split", "correct"] := by
  intro r hr
  have := List.all_eq_true.mp (req_ok h) r hr
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  rcases this with h1 | ⟨⟨x, k⟩, hm, rfl, hk⟩
  · exact .inl h1
  · exact .inr ⟨k, hm, by simpa using hk⟩

@[gaimua_req "GM-GML-106"]
def candidates (count : Nat) (output : String) : J Unit :=
  req (count ≤ 1 || output == "preserved-with-differences") "F-GRD-CANDIDATES-BLENDED" "candidates"
    "several candidates are preserved with their differences, never blended into a consensus"

@[gaimua_req "GM-GML-107"]
def abstention (recordedAs : String) : J Unit :=
  req (recordedAs == "success") "F-GRD-ABSTENTION-AS-FAILURE" "disposition"
    "abstention where no faithful candidate fits is a successful terminal disposition"

/-! ## §51.5, §51.6 Minimisation and compatibility -/

def minimisationKinds : List String := ["declaration", "trace", "receipt-relative", "logical"]

@[gaimua_req "GM-GML-108"]
def minimisation (kind claimed : String) : J Unit := do
  req (minimisationKinds.contains kind) "F-GRD-MINIMISATION-UNQUALIFIED" "kind" "a minimisation names its kind"
  req (kind == claimed || claimed != "logical") "F-GRD-MINIMISATION-UNQUALIFIED" "claim"
    s!"a {kind} minimisation is not logical minimality"

@[gaimua_req "GM-GML-109"]
def independence (basis : String) (objectTheory metatheory : String) (receipts : List String) : J Unit :=
  req (basis != "absence-in-dependency-graph" && !objectTheory.isEmpty && !metatheory.isEmpty && !receipts.isEmpty)
    "F-GRD-INDEPENDENCE-FROM-ABSENCE" "independence"
    "independence carries its object theory, metatheory and receipts; absence in a graph proves none"

@[gaimua_req "GM-GML-110"]
def minimisedTrace (originalKept : Bool) (derivedFrom : String) : J Unit :=
  req (originalKept && !derivedFrom.isEmpty) "F-GRD-TRACE-REPLACES-RECEIPT" "trace"
    "a minimised trace is a derived artifact beside the preserved original receipt"

def compatibilityDimensions : List String :=
  ["lexical-acceptance", "syntactic-acceptance", "semantic-preservation", "validation-rule-preservation",
   "canonical-form-preservation", "migration-completeness", "capability-equivalence", "replay-equivalence",
   "diagnostic-stability"]

@[gaimua_req "GM-GML-111"]
def compatibility (direction profileVersion : String) (dims : List String) (basis : String) : J Unit := do
  req (!direction.isEmpty && !profileVersion.isEmpty && !dims.isEmpty && dims.all compatibilityDimensions.contains)
    "F-GRD-COMPAT-INFERRED" "profile" "a compatibility claim names its direction, profile version and dimensions"
  req (!["version-ordering", "naming", "publication-time", "lineage"].contains basis) "F-GRD-COMPAT-INFERRED" "basis"
    s!"compatibility is not inferred from {basis}"

@[gaimua_req "GM-GML-112"]
def reviseProfile (inPlace : Bool) (activates : Bool) : J Unit := do
  req (!inPlace) "F-GRD-PROFILE-REVISED" "profile" "a revised assessment issues a new profile version"
  req (!activates) "F-GRD-PROFILE-REVISED" "activation" "a profile does not activate a package"

@[gaimua_req "GM-GML-113"]
def migration (fromVersion toVersion trigger : String) : J Unit :=
  req (!fromVersion.isEmpty && !toVersion.isEmpty && trigger == "explicit-contract") "F-GRD-MIGRATION-IMPLICIT" "migration"
    s!"a migration is an explicit contract between exact versions, not a side effect of {trigger}"

/-! ## §51.7, §51.8 Fidelity and validation -/

/-- The level of a fidelity coordinate. -/
inductive Level where
  | failed | unresolved | partial_ | exact
  deriving DecidableEq, Repr

def Level.rank : Level → Nat
  | .failed => 0 | .unresolved => 1 | .partial_ => 2 | .exact => 3

def Level.tag : Level → String
  | .failed => "failed" | .unresolved => "unresolved" | .partial_ => "partial" | .exact => "exact"

def Level.ofTag? (s : String) : Option Level :=
  [Level.failed, .unresolved, .partial_, .exact].find? (·.tag == s)

def fidelityCoordinates : List String := ["source", "target", "foundation", "status", "provenance"]

/-- The weakest of the coordinates. -/
def weakest : List Level → Level
  | [] => .exact
  | x :: xs => if x.rank < (weakest xs).rank then x else weakest xs

theorem weakest_le : ∀ (ls : List Level), ∀ l ∈ ls, (weakest ls).rank ≤ l.rank
  | [], l, h => absurd h (by simp)
  | x :: xs, l, h => by
    simp only [weakest]
    rcases List.mem_cons.mp h with rfl | h
    · split <;> omega
    · have := weakest_le xs l h
      split <;> omega

/-- A grounding result reports all five coordinates; its strength is the weakest of them. -/
@[gaimua_req "GM-GML-114"]
def grounding (coords : List (String × Level)) (reported : Level) : J Unit := do
  req (fidelityCoordinates.all fun c => (coords.filter (·.1 == c)).length == 1) "F-GRD-FIDELITY-MAXIMISED" "coordinates"
    "a grounding result reports each of the five fidelity coordinates"
  req (reported == weakest (coords.map (·.2))) "F-GRD-FIDELITY-MAXIMISED" "strength"
    s!"the strength of a grounding result is its weakest coordinate, {(weakest (coords.map (·.2))).tag}"

/-- The reported strength is no stronger than any coordinate. -/
@[gaimua_req "GM-GML-114"]
theorem strength_le (cs : List (String × Level)) (r : Level) (h : grounding cs r = .ok ()) :
    ∀ c ∈ cs, r.rank ≤ c.2.rank := by
  unfold grounding at h
  obtain ⟨_, h2⟩ := req_bind_ok h
  have := req_ok h2
  simp only [beq_iff_eq] at this
  intro c hc
  rw [this]
  exact weakest_le _ _ (List.mem_map_of_mem hc)

/-- An accurate record of what a source asserts does not establish the assertion; a foundation tag is not erased. -/
@[gaimua_req "GM-GML-115"]
def fromRecord (claim : String) : J Unit :=
  req (claim == "the-source-asserts") "F-GRD-RECORD-AS-TRUTH" "claim"
    "accurately recording that a source asserts something does not establish it"

@[gaimua_req "GM-GML-115"]
def moveTerm (fromFoundation toFoundation : String) (tagKept : Bool) (bridge : String) : J Unit :=
  req (fromFoundation == toFoundation || (tagKept && !bridge.isEmpty)) "F-GRD-FOUNDATION-ERASED" "foundation"
    "a term is moved between foundations only along a declared bridge with its tag kept"

/-- Each root acts only within its authority. -/
@[gaimua_req "GM-GML-116"]
def rootAct (root act_ : String) : J Unit :=
  req (match root with
    | "semantic-validator" => act_ == "validate-semantics"
    | "proof-replay" => act_ == "replay-proof"
    | "provenance-checkpoint" => act_ == "checkpoint-history"
    | _ => false) "F-GRD-ROOT-RECONFIGURED" "root" s!"a {root} may not {act_}"

def layers : List String :=
  ["envelope-schema", "source", "resolution", "foundation", "semantic", "target", "dependency"]

@[gaimua_req "GM-GML-117"]
def validationReport (report : List (String × String)) (single : Bool) : J Unit :=
  req (!single && layers.all fun l => (report.filter (·.1 == l)).length == 1 &&
      report.any fun (k, v) => k == l && !v.isEmpty) "F-GRD-LAYERS-COLLAPSED" "layers"
    "validation is reported layer by layer, each with its scoped judgment"

@[gaimua_req "GM-GML-118"]
def epistemicLayer (inputStatus outputStatus : String) (compatibilityFromLayers : Bool) : J Unit := do
  req (!(["candidate", "disputed", "extracted", "research"].contains inputStatus && outputStatus == "proof"))
    "F-GRD-STATUS-LAUNDERED" "status" s!"no validation step converts {inputStatus} status into proof"
  req (!compatibilityFromLayers) "F-GRD-STATUS-LAUNDERED" "compatibility"
    "compatibility and effectivity are evidenced separately from the validation layers"

@[gaimua_req "GM-GML-119"]
def attachment (producer assessor : String) (authorisationEffect : Bool) : J Unit := do
  req (!authorisationEffect) "F-GRD-SELF-ASSESSED" "attachment" "a producer attachment carries no authorisation effect"
  req (producer != assessor) "F-GRD-SELF-ASSESSED" "assessor" "a candidate does not amend its own assessment"

end GaiMua.Language.Grounding
