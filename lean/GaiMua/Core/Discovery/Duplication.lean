module

public import GaiMua.Core.Universe.Boundary

/-!
# Chapter 76: falsifiers, novelty and duplication — what may be concluded from a comparison

The comparison itself is a heuristic of ring R2 (ALG-119, `judge novelty_analyzer`). This module is ring R1: it judges
what may be said about its output. Every judgment returns its record or a typed failure of §76.6.

* **Three assertions** (`[GM-RMD-046]`): similarity, equivalence and novelty are separate assertions with their own
  evidence; none is derived from another (`assertion`).
* **Scores** (`[GM-RMD-047]`): every score keeps its model, pipeline, snapshot and domain; no fusion into one
  authority-bearing value, no reading as a probability (`scores`).
* **Scope first** (`[GM-RMD-048]`): no duplicate with an undischarged bridge, no theorem-name match without a
  hypothesis match (`alignment`).
* **Dimensions and snapshots** (`[GM-RMD-049]`, `[GM-RMD-050]`): a request names one of five dimensions and is answered
  in it; a search runs on a declared snapshot, and a negative result is only "no match under the declared conditions"
  (`request`).
* **Chronology** (`[GM-RMD-051]`): dates keep their evidentiary kind; priority is not adjudicated, a conflict is not an
  allegation (`chronology`).
* **Relations** (`[GM-RMD-052]`–`[GM-RMD-054]`): one of the sixteen typed relations; no duplicate edge from a retrieval
  relation; an equivalence only on both directions' independently issued receipts with matching fields, never from a
  score, a vote, generated text or the analyzer's own trace; an obligation pair stays at potential while a term is
  unresolved (`relation`, `equivalence`, `pairStatus`).
* **Queue, publication, status** (`[GM-RMD-055]`–`[GM-RMD-058]`): the review queue keeps its five channels; a published
  statement takes one of the four permitted forms with its coverage; the analyzer's status is one of three values, never
  a confirmed duplicate or an established novelty; and the three distinctions survive rendering (`render_injective`).
-/

@[expose] public section

namespace GaiMua.Duplication

open Check Identity Universe

/-! ## Assertions and scores -/

/-- `[GM-RMD-046]`: an assertion of `kind` (similarity, equivalence or novelty) and the kind of its evidence. -/
@[gaimua_req "GM-RMD-046"]
def assertion (kind evidenceKind : String) : J Unit := do
  req (["similarity", "equivalence", "novelty"].contains kind) "F-NOV-MALFORMED-CANDIDATE" "assertion"
    "an assertion is a similarity, an equivalence or a novelty claim"
  req (kind == "similarity" || evidenceKind != "similarity-score") "F-DER-SIMILARITY-AS-EQUIVALENCE" "evidence"
    s!"a {kind} is not derived from a similarity score"
  req (kind != "novelty" || evidenceKind != "equivalence-absent") "F-NOV-STATUS-OVERREACH" "evidence"
    "novelty is not derived from the absence of an equivalence"

structure Score where
  domain : String
  model : String
  pipeline : String
  snapshot : String
  deriving Repr

/-- `[GM-RMD-047]`: a score vector, kept whole; `fused` and `asProbability` are the two forbidden readings. -/
@[gaimua_req "GM-RMD-047"]
def scores (ss : List Score) (fused asProbability : Bool) : J Unit := do
  req (!ss.isEmpty && ss.all fun s => !s.domain.isEmpty && !s.model.isEmpty && !s.pipeline.isEmpty &&
    !s.snapshot.isEmpty) "F-NOV-METRIC-FAILURE" "scores" "each score keeps its model, pipeline, snapshot and domain"
  req (!fused && !asProbability) "F-NOV-SCALAR-FUSION" "scores"
    "heterogeneous scores are not fused into one authority-bearing value or read as a probability"

/-- An accepted score vector is complete and neither fused nor read as a probability. -/
@[gaimua_req "GM-RMD-047"]
theorem scores_sound {ss : List Score} {f a : Bool} (h : scores ss f a = .ok ()) : ss ≠ [] ∧ f = false ∧ a = false := by
  obtain ⟨h1, h⟩ := req_bind_ok h
  have h2 := req_ok h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h1 h2
  exact ⟨h1.1, h2.1, h2.2⟩

/-! ## Scope, dimension, snapshot, chronology -/

/-- `[GM-RMD-048]`: the alignment a duplicate is read from. -/
@[gaimua_req "GM-RMD-048"]
def alignment (aligned : Bool) (nameMatch hypothesisMatch : Bool) (openBridges : List String) (claimsDuplicate : Bool) :
    J Unit := do
  req aligned "F-NOV-INCOMPARABLE-SCOPE" "alignment" "the scope alignment is computed before any similarity is read"
  req (!nameMatch || hypothesisMatch) "F-NOV-NAME-MATCH" "hypotheses" "a theorem-name match is no match without its hypotheses"
  req (!claimsDuplicate || openBridges.isEmpty) "F-NOV-BRIDGE-MISSING" "bridges"
    "with a bridging obligation undischarged the result is potentially subsumed, not a duplicate"

def dimensions : List String := ["statement", "proof", "method", "application", "formulation"]
def snapshotFields : List String :=
  ["sources", "editions", "languages", "date_range", "locator_status", "ingest_frontiers", "known_exclusions"]

/-- `[GM-RMD-049]`, `[GM-RMD-050]`: a novelty request and the reading of its result. -/
@[gaimua_req "GM-RMD-049" "GM-RMD-050"]
def request (dimension answered : String) (snapshot : List String) (negativeReading : String) : J Unit := do
  req (dimensions.contains dimension && answered == dimension) "F-NOV-STATUS-OVERREACH" "dimension"
    "a request names one of the five dimensions and is answered in that dimension only"
  req (snapshotFields.all snapshot.contains) "F-NOV-SNAPSHOT-UNAVAILABLE" "snapshot"
    "the corpus snapshot declares sources, editions, languages, dates, locators, frontiers and exclusions"
  req (negativeReading == "" || negativeReading == "no-match-under-declared-conditions") "F-NOV-DISTINCTION-COLLAPSED"
    "result" "a negative result is the absence of a match under the declared conditions, not novelty"

/-- `[GM-RMD-051]`: a chronology is recorded, never adjudicated. -/
@[gaimua_req "GM-RMD-051"]
def chronology (datesWithKind : Bool) (reading : String) : J Unit := do
  req datesWithKind "F-NOV-CHRONOLOGY-CONFLICT" "dates" "declared dates and lineages keep their evidentiary kind"
  req (!["priority", "allegation", "misconduct"].contains reading) "F-NOV-CHRONOLOGY-CONFLICT" "reading"
    "a chronology conflict is reported, never adjudicated as priority or as an allegation"

/-! ## Relations and equivalence -/

def relations : List String :=
  ["byte-identical", "canonically-identical", "alpha-equivalent", "definitionally-equal", "syntactically-similar",
   "structurally-similar", "semantically-retrieved", "specialization-of", "generalization-of", "implies",
   "implied-by", "proved-equivalent", "potentially-equivalent", "historically-related", "incomparable", "unknown"]

def retrieval : List String := ["syntactically-similar", "structurally-similar", "semantically-retrieved"]

/-- `[GM-RMD-052]`: a typed relation, and whether a duplicate edge is drawn from it. -/
@[gaimua_req "GM-RMD-052"]
def relation (r : String) (duplicateEdge : Bool) : J Unit := do
  req (relations.contains r) "F-NOV-DISTINCTION-COLLAPSED" "relation" "a comparison is one of the sixteen typed relations"
  req (!duplicateEdge || !retrieval.contains r) "F-DER-SIMILARITY-AS-EQUIVALENCE" "edge"
    "a retrieval relation justifies inspection, not a duplicate edge"

structure Receipt where
  issuer : String
  scope : String
  definitions : String
  universes : String
  axioms : String
  environment : String
  deriving DecidableEq, Repr

def Receipt.fabricated (r : Receipt) : Bool :=
  ["score", "vote", "generated-text", "own-trace"].contains r.issuer

def Receipt.agrees (a b : Receipt) : Bool :=
  a.scope == b.scope && a.definitions == b.definitions && a.universes == b.universes && a.axioms == b.axioms &&
    a.environment == b.environment

/-- `[GM-RMD-053]`: an equivalence label on the receipts of both directions. -/
@[gaimua_req "GM-RMD-053"]
def equivalence (forward backward : Option Receipt) : J Unit :=
  match forward, backward with
  | some f, some b => do
    req (!f.fabricated && !b.fabricated) "F-NOV-RECEIPT-FABRICATED" "receipt"
      "a receipt is issued by a checker, never populated from a score, a vote, generated text or the analyzer's trace"
    req (f.agrees b) "F-NOV-ONE-WAY-ONLY" "receipt" "both directions match in scope, definitions, universes, axioms and environment"
  | _, _ => refuse "F-NOV-ONE-WAY-ONLY" "receipt" "one direction is supported; the converse remains open"

/-- An accepted equivalence rests on two receipts, neither fabricated, agreeing in every field. -/
@[gaimua_req "GM-RMD-053"]
theorem equivalence_sound {f b : Option Receipt} (h : equivalence f b = .ok ()) :
    ∃ x y, f = some x ∧ b = some y ∧ x.fabricated = false ∧ y.fabricated = false ∧ x.agrees y = true := by
  match f, b, h with
  | some x, some y, h =>
    obtain ⟨h1, h⟩ := req_bind_ok h
    have h2 := req_ok h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    exact ⟨x, y, rfl, rfl, h1.1, h1.2, h2⟩

/-- `[GM-RMD-054]`: the status of an equivalence obligation pair. -/
@[gaimua_req "GM-RMD-054"]
def pairStatus (status : String) (unresolvedTerms : Nat) (unverifiedTranslation fromRouting : Bool) : J Unit := do
  req (status == "potential" || (unresolvedTerms == 0 && !unverifiedTranslation)) "F-NOV-UNRESOLVED-DEFINITION"
    "status" "the status of the pair stays at potential while a term or a translation is unresolved"
  req (!fromRouting || status == "potential") "F-NOV-STATUS-OVERREACH" "status"
    "a routing heuristic does not return an adjudicated relation"

/-! ## Review queue, publication, analyzer status, rendering -/

def channels : List String := ["exact", "structural", "formal", "semantic", "provenance"]

/-- `[GM-RMD-055]`: the review queue keeps every channel; a ranked list is not an adjudication. -/
@[gaimua_req "GM-RMD-055"]
def reviewQueue (present : List String) (adjudicates : Bool) : J Unit := do
  req (channels.all present.contains) "F-NOV-SCALAR-FUSION" "channels" "one score domain does not suppress another"
  req (!adjudicates) "F-NOV-STATUS-OVERREACH" "queue" "a ranked list is not an adjudication"

def permittedForms : List String :=
  ["no-equivalent-found-in-declared-corpus", "potential-duplicates", "one-implication-verified-converse-open",
   "novelty-unresolved-pending-review"]

/-- `[GM-RMD-056]`: a published statement, one of the four permitted forms, with its coverage attached. -/
@[gaimua_req "GM-RMD-056"]
def publish (form coverage : String) : J Unit :=
  req (permittedForms.contains form && !coverage.isEmpty) "F-NOV-PROHIBITED-PUBLICATION" "statement"
    "a novelty or duplication statement takes one of the four permitted forms with its corpus coverage"

/-- An accepted publication is one of the four permitted forms and carries its coverage. -/
@[gaimua_req "GM-RMD-056"]
theorem publish_sound {f c : String} (h : publish f c = .ok ()) : f ∈ permittedForms ∧ c ≠ "" := by
  have := req_ok h
  simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', String.isEmpty_eq_false_iff] at this
  exact this

inductive Status where
  | potentialDuplicate | noMatchInDeclaredSearch | noveltyUnresolved
  deriving DecidableEq, Repr

def Status.ofString : String → Option Status
  | "potential-duplicate" => some .potentialDuplicate
  | "no-match-in-declared-search" => some .noMatchInDeclaredSearch
  | "novelty-unresolved" => some .noveltyUnresolved
  | _ => none

/-- `[GM-RMD-057]`: the analyzer's status, one of three; the forbidden labels and metrics are refused. -/
@[gaimua_req "GM-RMD-057"]
def analyzerStatus (s : String) (labels : Nat) (metric : String) : J Status := do
  req (!["duplicate-confirmed", "novelty-established"].contains s) "F-NOV-STATUS-OVERREACH" "status"
    "the analyzer cannot emit duplicate_confirmed or novelty_established"
  req (labels == 7 && metric != "automated-novelty-proof-rate") "F-NOV-DISTINCTION-COLLAPSED" "evaluation"
    "the seven evaluation labels are not collapsed into a binary, and there is no novelty-proof rate"
  match Status.ofString s with
  | some st => pure st
  | none => refuse "F-NOV-STATUS-OVERREACH" "status" "the status is one of the three permitted values"

/-- `[GM-RMD-058]`: the rendering of a status, of a match result and of a chronology. -/
@[gaimua_req "GM-RMD-058"]
def render : String → String
  | "no-match" => "no candidate satisfying the declared conditions was found in this corpus and budget"
  | "novel" => "established as novel by an external adjudication"
  | "potential-duplicate" => "potential duplicate: equivalence remains open"
  | "duplicate" => "duplicate, adjudicated externally"
  | "chronology-conflict" => "declared dates or lineages disagree"
  | "allegation" => "an allegation, made outside the analyzer"
  | s => s

/-- **The three distinctions survive rendering.** -/
@[gaimua_req "GM-RMD-058"]
theorem render_distinct :
    render "no-match" ≠ render "novel" ∧ render "potential-duplicate" ≠ render "duplicate" ∧
      render "chronology-conflict" ≠ render "allegation" := by decide

/-! ## Controls (decided by the kernel), one per conformance test of §76.9 -/

def code {α : Type} : J α → String
  | .error r => r.code
  | .ok _ => ""

def rc (issuer : String) : Receipt := ⟨issuer, "s", "d", "u", "a", "e"⟩

/-- T-NOV-001 to T-NOV-013. -/
@[gaimua_req "GM-RMD-046" "GM-RMD-047" "GM-RMD-048" "GM-RMD-049" "GM-RMD-050" "GM-RMD-051" "GM-RMD-052"
  "GM-RMD-053" "GM-RMD-054" "GM-RMD-055" "GM-RMD-056" "GM-RMD-057"]
theorem controls :
    code (assertion "equivalence" "similarity-score") = "F-DER-SIMILARITY-AS-EQUIVALENCE" ∧
    code (scores [⟨"semantic", "m", "p", "s"⟩] true false) = "F-NOV-SCALAR-FUSION" ∧
    code (alignment true true false [] true) = "F-NOV-NAME-MATCH" ∧
    code (alignment true false false ["domain inclusion"] true) = "F-NOV-BRIDGE-MISSING" ∧
    code (request "proof" "statement" snapshotFields "") = "F-NOV-STATUS-OVERREACH" ∧
    code (request "statement" "statement" ["sources"] "") = "F-NOV-SNAPSHOT-UNAVAILABLE" ∧
    code (request "statement" "statement" snapshotFields "novel") = "F-NOV-DISTINCTION-COLLAPSED" ∧
    code (chronology true "priority") = "F-NOV-CHRONOLOGY-CONFLICT" ∧
    code (relation "semantically-retrieved" true) = "F-DER-SIMILARITY-AS-EQUIVALENCE" ∧
    code (equivalence (some (rc "kernel")) none) = "F-NOV-ONE-WAY-ONLY" ∧
    code (equivalence (some (rc "vote")) (some (rc "kernel"))) = "F-NOV-RECEIPT-FABRICATED" ∧
    code (equivalence (some (rc "kernel")) (some (rc "kernel"))) = "" ∧
    code (pairStatus "proved-equivalent" 1 false false) = "F-NOV-UNRESOLVED-DEFINITION" ∧
    code (reviewQueue ["exact", "semantic"] false) = "F-NOV-SCALAR-FUSION" ∧
    code (publish "AI-proved-novel" "snapshot v1") = "F-NOV-PROHIBITED-PUBLICATION" ∧
    code (analyzerStatus "novelty-established" 7 "") = "F-NOV-STATUS-OVERREACH" ∧
    code (analyzerStatus "novelty-unresolved" 2 "") = "F-NOV-DISTINCTION-COLLAPSED" ∧
    code (analyzerStatus "novelty-unresolved" 7 "") = "" := by decide +kernel

end GaiMua.Duplication
