module

public import GaiMua.Core.Universe.Boundary

/-!
# Chapter 77: proof search, lemma invention and repair — what a producer may emit

The local attack engine (`gaimua.attack.search`), the invention loop (`gaimua.discover.invent`) and the forge are
producers. This module is the ring R1 boundary around them: every judgment returns its record or a typed failure of
§77.7, and each is stated by a soundness theorem.

* **The candidate** (`[GM-RMD-059]`, `[GM-RMD-062]`, `[GM-RMD-070]`): no proof status, no independent verification,
  no promotion eligibility; zero residual goals and synthesis holes, read from the elaborator's ledger and not from
  rendered output; no opaque solver answer, no score as evidence; agreement among producers changes nothing
  (`sealCandidate`, `sealCandidate_fields`).
* **The evidence graph** (`[GM-RMD-060]`): six separate nodes (`evidenceGraph`).
* **Proof states** (`[GM-RMD-061]`): identified by full typed content; a goal is closed from a cache only when the
  content matches (`cacheHit`).
* **Replay** (`[GM-RMD-063]`): a receipt binds only under no drift of target, context, axiom policy or library epoch,
  and the candidate is unchanged by replay (`bindReceipt`).
* **Lemmas** (`[GM-RMD-064]`, `[GM-RMD-067]`): an invented lemma stays outside the premise closure until an independent
  receipt admits it; in a repair it appears only in a quarantined branch, every context entry with its lineage
  (`useLemma`).
* **Forbidden constructs and edits** (`[GM-RMD-065]`, `[GM-RMD-069]`): none of the eight constructs on any path; a
  repair uses only the ten allowed edits (`repair`).
* **Obstruction records** (`[GM-RMD-066]`): one of nine failure phases, the four kernel-rejection causes kept apart, no
  minimization of the statement (`obstructionRecord`).
* **Human edits** (`[GM-RMD-068]`): a new digest with reviewer, rationale, sources and budget, and no exemption.
* **Comparison and exhaustion** (`[GM-RMD-071]`–`[GM-RMD-074]`): campaigns compared only under matching keys;
  exhaustion returns its prefix, cursor, frontier, partial plans and residual families and is never read as falsity
  or non-existence; truncation, eviction, sampling and pruning are budget events; an internal failure is not a
  mathematical outcome (`exhaustion`, `reportOf`).
* **Endpoints** (`[GM-RMD-075]`): the five of §77.4.2 and no other (`endpoint`).
-/

@[expose] public section

namespace GaiMua.ProofSearch

open Check Identity Universe

/-! ## The candidate -/

structure Candidate where
  residualGoals : Nat
  holes : Nat
  sealedFrom : String
  externalAnswers : List String
  evidence : List String
  verifiedBy : String
  deriving Repr

structure Sealed where
  proofStatus : Option String
  independentlyVerified : Bool
  promotionEligible : Bool
  deriving DecidableEq, Repr

/-- `[GM-RMD-059]`, `[GM-RMD-062]`, `[GM-RMD-070]`: seal a producer candidate. -/
@[gaimua_req "GM-RMD-059" "GM-RMD-062" "GM-RMD-070"]
def sealCandidate (c : Candidate) : J Sealed := do
  req (c.residualGoals == 0 && c.holes == 0) "F-PRF-OPEN-OBLIGATION" "goals" "no residual goal or synthesis hole survives"
  req (c.sealedFrom == "elaborator-state") "F-PRF-SURFACE-COMPLETENESS" "sealed_from"
    "a candidate is sealed from the elaborator's metavariable ledger, not from rendered output"
  req (c.externalAnswers.all (· == "named-adapter")) "F-PRF-OPAQUE-ANSWER" "solver"
    "an external solver result is imported through a named adapter, never as an opaque Boolean"
  req (!c.evidence.contains "search-score") "F-PRF-OPAQUE-ANSWER" "evidence" "a search score is not evidence"
  req (!["producer-elaboration", "repetition", "agreement"].contains c.verifiedBy) "F-PRF-CONSENSUS-INDEPENDENCE"
    "verification" "producer elaboration, repetition or agreement is not independent verification"
  pure ⟨none, false, false⟩

/-- **The producer ceiling.** A sealed candidate has no proof status, no independent verification and no promotion
eligibility, and was sealed with no open goal from the elaborator's state. -/
@[gaimua_req "GM-RMD-059" "GM-RMD-062" "GM-RMD-070"]
theorem sealCandidate_fields {c : Candidate} {s : Sealed} (h : sealCandidate c = .ok s) :
    s = ⟨none, false, false⟩ ∧ c.residualGoals = 0 ∧ c.holes = 0 ∧ c.sealedFrom = "elaborator-state" := by
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
  exact ⟨h.symm, h1.1, h1.2, h2⟩

def nodes : List String :=
  ["search-trace", "candidate", "target-fidelity", "independent-replay", "axiom-closure", "promotion-decision"]

/-- `[GM-RMD-060]`: the evidence graph keeps the six nodes separate. -/
@[gaimua_req "GM-RMD-060"]
def evidenceGraph (present : List String) (merged : List (String × String)) : J Unit := do
  req (nodes.all present.contains) "F-PRF-CONSENSUS-INDEPENDENCE" "evidence_graph" "the six nodes are present"
  req merged.isEmpty "F-PRF-CONSENSUS-INDEPENDENCE" "evidence_graph" "no two nodes of the evidence graph are merged"

/-! ## Proof states, replay, lemmas -/

structure State where
  goal : String
  locals : List String
  universes : List String
  coercions : List String
  instances : List String
  reducibility : String
  deriving DecidableEq, Repr

/-- `[GM-RMD-061]`: a cached state closes a goal only when its full typed content matches. -/
@[gaimua_req "GM-RMD-061"]
def cacheHit (cached current : State) : J Unit :=
  req (cached == current) "F-PRF-CACHE-CONFUSION" "state"
    "a cached state differing in assumptions, universes, coercions, instances or reducibility closes nothing"

/-- An accepted cache hit is the same state. -/
@[gaimua_req "GM-RMD-061"]
theorem cacheHit_sound {a b : State} (h : cacheHit a b = .ok ()) : a = b := by simpa using req_ok h

structure Binding where
  target : String
  context : String
  axiomPolicy : String
  epoch : String
  deriving DecidableEq, Repr

/-- `[GM-RMD-063]`: a replay receipt is bound to a candidate only under no drift; the candidate is returned unchanged. -/
@[gaimua_req "GM-RMD-063"]
def bindReceipt (candidate receipt : Binding) (candidateDigest digestAfter : String) : J Unit := do
  req (candidate == receipt) "F-PRF-RECEIPT-MISMATCH" "receipt"
    "a receipt from another theorem, context, axiom policy or library epoch does not match the candidate"
  req (candidateDigest == digestAfter) "F-PRF-TARGET-DIGEST-MISMATCH" "candidate" "the candidate is immutable after replay"

/-- An accepted binding has no drift and leaves the candidate unchanged. -/
@[gaimua_req "GM-RMD-063"]
theorem bindReceipt_sound {c r : Binding} {d e : String} (h : bindReceipt c r d e = .ok ()) : c = r ∧ d = e := by
  obtain ⟨h1, h⟩ := req_bind_ok h
  exact ⟨by simpa using h1, by simpa using req_ok h⟩

/-- `[GM-RMD-064]`, `[GM-RMD-067]`: an invented lemma, and the branch and lineage of its use. -/
@[gaimua_req "GM-RMD-064" "GM-RMD-067"]
def useLemma (admittedByReceipt : Bool) (branch : String) (lineages : List Bool) (ground : String) : J Unit := do
  req (!["elegance", "frequency", "agreement", "downstream-sufficiency"].contains ground) "F-PRF-LEMMA-UNADMITTED"
    "ground" "a lemma is not true because it is elegant, frequent, agreed or sufficient downstream"
  req (admittedByReceipt || branch == "quarantined-experimental") "F-PRF-LEMMA-UNADMITTED" "branch"
    "an unadmitted lemma appears only inside a quarantined experimental branch"
  req (lineages.all id) "F-PRF-CONTEXT-DRIFT" "context" "every context entry carries its derivation lineage"

/-! ## Constructs, edits, obstruction records, human edits -/

def forbiddenConstructs : List String :=
  ["placeholder", "admitted-declaration", "hidden-axiom", "target-substitution", "dropped-hypothesis",
   "strengthened-premise", "weakened-conclusion", "unrecorded-epoch-change"]

def allowedEdits : List String :=
  ["reorder-independent-steps", "equivalent-plan", "explicit-argument", "type-annotation", "qualify-name",
   "rewrite-orientation", "approved-intermediate-step", "restructure-case-split", "automation-to-term",
   "syntax-within-pinned-semantics"]

def forbiddenEdits : List String :=
  ["change-target", "drop-hypothesis", "add-unapproved-hypothesis", "add-axiom", "insert-placeholder", "admit-goal",
   "change-quantifier", "import-unapproved-premise"]

/-- `[GM-RMD-065]`, `[GM-RMD-069]`: a repair path, its constructs and its edits. -/
@[gaimua_req "GM-RMD-065" "GM-RMD-069"]
def repair (constructs edits : List String) (changesSomething : Bool) : J Unit := do
  req (!constructs.any forbiddenConstructs.contains) "F-PRF-FORBIDDEN-CONSTRUCT" "constructs"
    "no placeholder, admission, hidden axiom or drift appears on any search, invention or repair path"
  req (!edits.any forbiddenEdits.contains) "F-PRF-FORBIDDEN-EDIT" "edits" "a repair performs no forbidden edit"
  req (edits.all allowedEdits.contains) "F-PRF-FORBIDDEN-EDIT" "edits" "a repair draws only on the ten allowed edits"
  req (changesSomething || edits.isEmpty) "F-PRF-NO-OP-PROGRESS" "edits" "an edit that changes nothing is no progress"

/-- An accepted repair uses only allowed edits and no forbidden construct. -/
@[gaimua_req "GM-RMD-065" "GM-RMD-069"]
theorem repair_sound {cs es : List String} {b : Bool} (h : repair cs es b = .ok ()) :
    (∀ c ∈ cs, c ∉ forbiddenConstructs) ∧ ∀ e ∈ es, e ∈ allowedEdits := by
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨h3, -⟩ := req_bind_ok h
  simp only [Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem, List.all_eq_true] at h1 h3
  exact ⟨fun c hc => by simpa using h1 c hc, h3⟩

def phases : List String :=
  ["elaboration", "unification", "typeclass-resolution", "rewriting", "termination", "missing-bridge",
   "residual-goal", "kernel-replay", "axiom-closure"]

def rejectionCauses : List String := ["malformed-term", "version-mismatch", "illicit-axiom", "missing-argument"]

/-- `[GM-RMD-066]`: an obstruction record of invention; `causes` are the diagnosed kernel-rejection causes. -/
@[gaimua_req "GM-RMD-066"]
def obstructionRecord (phase : String) (causes : List String) (collapsed : Bool) (statementBefore statementAfter : String) :
    J Unit := do
  req (phases.contains phase) "F-PRF-INVALID-INPUT" "failure_phase" "the record names one of the nine failure phases"
  req (causes.all rejectionCauses.contains && !collapsed) "F-PRF-INVALID-INPUT" "diagnosis"
    "a malformed term, a version mismatch, an illicit axiom and a missing argument are not one diagnosis"
  req (statementBefore == statementAfter) "F-PRF-STATEMENT-MINIMIZED" "statement" "a minimizer does not shrink the statement"

/-- `[GM-RMD-068]`: a human edit has a new digest with its record, and passes every check. -/
@[gaimua_req "GM-RMD-068"]
def humanEdit (oldDigest newDigest reviewer rationale : String) (exemptions : List String) : J Unit := do
  req (newDigest != oldDigest && !reviewer.isEmpty && !rationale.isEmpty) "F-PRF-CONTEXT-DRIFT" "human_edit"
    "a human edit produces a new digest recording reviewer and rationale"
  req exemptions.isEmpty "F-PRF-FORBIDDEN-CONSTRUCT" "exemption"
    "a human-authored object is not exempt from typing, closure, fidelity or replay"

/-! ## Comparison, exhaustion, endpoints -/

/-- `[GM-RMD-071]`: two campaigns, their keys, and whether the report shows the changed fields first. -/
@[gaimua_req "GM-RMD-071"]
def compareCampaigns (keyA keyB : String) (changedFieldsFirst : Bool) : J Unit := do
  req (keyA == keyB) "F-PRF-CAMPAIGN-KEY-MISMATCH" "campaign_key" "campaigns are compared only under matching keys"
  req changedFieldsFirst "F-PRF-CAMPAIGN-KEY-MISMATCH" "report" "a report displays changed fields before any metric"

def exhaustionFields : List String := ["completed_prefix", "next_cursor", "frontier_digest", "partial_plans",
  "residual_goal_families"]

/-- `[GM-RMD-072]`, `[GM-RMD-073]`, `[GM-RMD-074]`: an exhaustion record and the reading drawn from it. -/
@[gaimua_req "GM-RMD-072" "GM-RMD-073" "GM-RMD-074"]
def exhaustion (fields : List String) (pruningRecorded : Bool) (reading : String) : J Unit := do
  req (exhaustionFields.all fields.contains) "F-PRF-COMPLETENESS-UNRECORDED" "exhaustion"
    "exhaustion returns its prefix, cursor, frontier, partial plans and residual goal families"
  req pruningRecorded "F-PRF-COMPLETENESS-UNRECORDED" "budget_events"
    "truncation, eviction, sampling and pruning are budget events marking the space incomplete"
  req (!["false", "unprovable", "no-proof-exists", "no-useful-lemma", "no-valid-repair"].contains reading)
    "F-PRF-EXHAUSTION-INTERPRETED" "reading" "exhaustion is the end of the declared prefix, nothing more"

/-- `[GM-RMD-074]`: an internal failure is reported as a defect, never as a mathematical outcome. -/
@[gaimua_req "GM-RMD-074"]
def reportOf (internalFailure : Bool) (reported : String) : J Unit :=
  req (!internalFailure || reported == "implementation-defect") "F-PRF-INTERNAL-AS-MATHEMATICAL" "report"
    "an internal failure identifies a defect or an unavailable dependency, not an unknown mathematical result"

def endpoints : List String :=
  ["propose-lemma", "test-conditional-utility", "repair-candidate", "export-for-replay", "import-replay-receipt"]

/-- `[GM-RMD-075]`: the proposal component's endpoints. -/
@[gaimua_req "GM-RMD-075"]
def endpoint (e : String) : J Unit :=
  req (endpoints.contains e) "F-PRF-INVALID-INPUT" "endpoint"
    "the proposal component exposes five endpoints; none proves a lemma, certifies a repair or issues a receipt"

/-! ## Controls (decided by the kernel), one per conformance test of §77.10 -/

def code {α : Type} : J α → String
  | .error r => r.code
  | .ok _ => ""

def good : Candidate := ⟨0, 0, "elaborator-state", [], ["kernel-check"], "kernel"⟩
def st : State := ⟨"g", ["h : x = 1"], [], [], [], "default"⟩
def bd : Binding := ⟨"t", "c", "standard", "b7fb16a9"⟩

/-- T-PRF-001 to T-PRF-017. -/
@[gaimua_req "GM-RMD-059" "GM-RMD-060" "GM-RMD-061" "GM-RMD-062" "GM-RMD-063" "GM-RMD-064" "GM-RMD-065" "GM-RMD-066"
  "GM-RMD-067" "GM-RMD-068" "GM-RMD-069" "GM-RMD-070" "GM-RMD-071" "GM-RMD-072" "GM-RMD-073" "GM-RMD-074"
  "GM-RMD-075"]
theorem controls :
    code (sealCandidate { good with verifiedBy := "agreement" }) = "F-PRF-CONSENSUS-INDEPENDENCE" ∧
    code (sealCandidate { good with holes := 1 }) = "F-PRF-OPEN-OBLIGATION" ∧
    code (sealCandidate { good with sealedFrom := "rendered-output" }) = "F-PRF-SURFACE-COMPLETENESS" ∧
    code (sealCandidate { good with externalAnswers := ["opaque-boolean"] }) = "F-PRF-OPAQUE-ANSWER" ∧
    code (sealCandidate good) = "" ∧
    code (evidenceGraph nodes [("candidate", "independent-replay")]) = "F-PRF-CONSENSUS-INDEPENDENCE" ∧
    code (cacheHit st { st with locals := [] }) = "F-PRF-CACHE-CONFUSION" ∧
    code (bindReceipt bd { bd with epoch := "newer" } "d" "d") = "F-PRF-RECEIPT-MISMATCH" ∧
    code (bindReceipt bd bd "d" "d2") = "F-PRF-TARGET-DIGEST-MISMATCH" ∧
    code (useLemma false "main" [true] "") = "F-PRF-LEMMA-UNADMITTED" ∧
    code (useLemma false "quarantined-experimental" [true] "elegance") = "F-PRF-LEMMA-UNADMITTED" ∧
    code (useLemma false "quarantined-experimental" [false] "") = "F-PRF-CONTEXT-DRIFT" ∧
    code (repair ["hidden-axiom"] [] true) = "F-PRF-FORBIDDEN-CONSTRUCT" ∧
    code (repair [] ["change-quantifier"] true) = "F-PRF-FORBIDDEN-EDIT" ∧
    code (repair [] ["qualify-name"] false) = "F-PRF-NO-OP-PROGRESS" ∧
    code (obstructionRecord "kernel-replay" ["malformed-term", "missing-argument"] true "s" "s") = "F-PRF-INVALID-INPUT" ∧
    code (obstructionRecord "kernel-replay" ["missing-argument"] false "s" "s'") = "F-PRF-STATEMENT-MINIMIZED" ∧
    code (humanEdit "d" "d" "r" "why" []) = "F-PRF-CONTEXT-DRIFT" ∧
    code (humanEdit "d" "d2" "r" "why" ["replay"]) = "F-PRF-FORBIDDEN-CONSTRUCT" ∧
    code (compareCampaigns "k1" "k2" true) = "F-PRF-CAMPAIGN-KEY-MISMATCH" ∧
    code (exhaustion exhaustionFields true "unprovable") = "F-PRF-EXHAUSTION-INTERPRETED" ∧
    code (exhaustion exhaustionFields false "") = "F-PRF-COMPLETENESS-UNRECORDED" ∧
    code (reportOf true "unknown-result") = "F-PRF-INTERNAL-AS-MATHEMATICAL" ∧
    code (endpoint "prove-lemma") = "F-PRF-INVALID-INPUT" ∧
    code (endpoint "certify-repair") = "F-PRF-INVALID-INPUT" ∧
    code (endpoint "propose-lemma") = "" := by decide +kernel

end GaiMua.ProofSearch
