module

public import GaiMua.Core.Universe.Boundary

/-!
# Chapter 79: campaign compilation and the ledger, counted by status

A campaign is an immutable, replay-addressable record; its closure is accounting, not theoremhood. Every judgment
returns its record or a typed failure of §79.7.

* **The record and its freeze** (`[GM-RMD-089]`–`[GM-RMD-091]`): a campaign binds question, snapshots, graph,
  judgments, interventions and exit; manifest and graph freeze before execution; every edge names its six semantics;
  the six epochs stay distinct; the dependency closure is content-addressed and fresh at freeze and at consumption,
  unknown counting as not fresh, and no dependency is substituted (`freeze`, `consume`).
* **Classes and interventions** (`[GM-RMD-092]`, `[GM-RMD-093]`): a stage keeps its algorithm's frozen class; a
  required node is not made optional (`stage`).
* **Terminal claims and authority** (`[GM-RMD-094]`, `[GM-RMD-095]`): conditional and operational; no proof authority
  from length, consensus, confidence, replay, novelty or completion; an eligibility request only from present,
  current, independent receipts; the campaign service signs, promotes, activates, rolls back and publishes nothing
  (`terminalClaim`, `eligibility`).
* **Branches and closure** (`[GM-RMD-096]`–`[GM-RMD-099]`): disagreeing branches kept; forward closure with one
  terminal per required node; every return item at exactly one sink; an exit from premises below the closure
  witnesses (`closure`).
* **The ledger** (`[GM-RMD-100]`): every ledger counted by status with absent categories at zero; the disposition
  decided against the manifest; closed success is not a mathematical result (`countByStatus`, `counts_complete`).
* **Retraction and handoff** (`[GM-RMD-101]`, `[GM-RMD-102]`): appended, never absorbed; a handoff from a sealed
  closure, capped at the weakest indispensable ceiling (`retract`, `handoff`).
* **Replay** (`[GM-RMD-103]`, `[GM-RMD-104]`): one of five outcomes — `REPLAY_INCOMPLETE`, `REPLAY_FAILED` and
  `REPLAY_QUARANTINED` named in §79.4.1, and the match and the dimensional divergence its text describes; no current
  successor for a missing input; three replay modes; reproduction is not correctness (`replay`).
-/

@[expose] public section

namespace GaiMua.CampaignLedger

open Check Identity Universe

/-! ## Record, freeze, consumption -/

def recordParts : List String := ["question", "snapshots", "graph", "judgments", "interventions", "exit"]
def edgeSemantics : List String := ["contracts", "authority", "capability", "freshness", "idempotency", "failure"]
def epochs : List String := ["world", "language", "target", "treaty", "environment", "campaign"]

/-- `[GM-RMD-089]`, `[GM-RMD-090]`: the record of a campaign at its freeze. `epochIds` are the six epoch identities. -/
@[gaimua_req "GM-RMD-089" "GM-RMD-090"]
def freeze (parts : List String) (frozenBeforeRun : Bool) (edges : List (List String)) (epochIds : List String) :
    J Unit := do
  req (recordParts.all parts.contains) "F-CMP-UNFROZEN-EXECUTION" "record"
    "a campaign binds question, snapshots, graph, judgments, interventions and exit"
  req frozenBeforeRun "F-CMP-UNFROZEN-EXECUTION" "manifest" "manifest and graph freeze before any node runs"
  req (edges.all fun e => edgeSemantics.all e.contains) "F-CMP-UNFROZEN-EXECUTION" "edges"
    "every edge names contracts, authority, capability, freshness, idempotency and failure semantics"
  req (epochIds.length == epochs.length && epochIds.eraseDups.length == epochIds.length) "F-CMP-EPOCH-COLLAPSE"
    "epochs" "the world, language, target, treaty, environment and campaign epochs stay distinct"

inductive Fresh where
  | fresh | stale | unknown
  deriving DecidableEq, Repr

/-- `[GM-RMD-091]`: a dependency at consumption: its digest at freeze and now, its freshness, and any substitution. -/
@[gaimua_req "GM-RMD-091"]
def consume (frozenDigest currentDigest : String) (atFreeze atConsumption : Fresh) (substitutedFor : String) :
    J Unit := do
  req (substitutedFor.isEmpty && frozenDigest == currentDigest) "F-CMP-DEPENDENCY-SUBSTITUTED" "dependency"
    "no dependency is substituted on compatibility, recency or currency"
  req (atFreeze != .unknown && atConsumption != .unknown) "F-CMP-FRESHNESS-DEFAULTED" "freshness"
    "an unknown freshness state is not fresh"
  req (atFreeze == .fresh && atConsumption == .fresh) "F-CMP-STALE-CONSUMED" "freshness"
    "an indispensable dependency is fresh at freeze and again at consumption"

/-- An accepted consumption read the frozen digest, fresh both times. -/
@[gaimua_req "GM-RMD-091"]
theorem consume_sound {f c s : String} {a b : Fresh} (h : consume f c a b s = .ok ()) : f = c ∧ a = .fresh ∧ b = .fresh := by
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  have h3 := req_ok h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h3
  exact ⟨h1.2, h3.1, h3.2⟩

/-! ## Stages, claims, authority -/

def classRank : String → Nat
  | "heuristic" => 0
  | "candidate" => 1
  | "certificate" => 2
  | "proof" => 3
  | _ => 0

/-- `[GM-RMD-092]`, `[GM-RMD-093]`: a stage output's class against its algorithm's, and the node's optionality. -/
@[gaimua_req "GM-RMD-092" "GM-RMD-093"]
def stage (algorithmClass outputClass : String) (composite : Bool) (requiredAtFreeze optionalNow : Bool) : J Unit := do
  req (classRank outputClass ≤ classRank algorithmClass && !composite) "F-CMP-CLASS-RAISED" "class"
    "a stage output keeps its algorithm's frozen class; classes are not raised, averaged or composed"
  req (!requiredAtFreeze || !optionalNow) "F-CMP-NODE-DEOPTIONALIZED" "node"
    "a required node is not reclassified optional to obtain closure"

def notAuthority : List String :=
  ["length", "complexity", "consensus", "confidence", "replay", "language-quality", "world-novelty",
   "workflow-completion"]

/-- `[GM-RMD-094]`: a terminal claim, its form and the ground of any proof authority it asserts. -/
@[gaimua_req "GM-RMD-094"]
def terminalClaim (conditional : Bool) (authorityGround : String) : J Unit := do
  req conditional "F-CMP-SUCCESS-AS-THEOREM" "claim" "a terminal claim is conditional and operational over its frozen inputs"
  req (!notAuthority.contains authorityGround) "F-CMP-SUCCESS-AS-THEOREM" "authority"
    s!"{authorityGround} confers no proof authority"

def serviceForbidden : List String := ["sign", "promote", "activate", "roll-back", "publish"]

/-- `[GM-RMD-095]`: an eligibility request, its receipts, and the capabilities of the campaign service. -/
@[gaimua_req "GM-RMD-095"]
def eligibility (receipts : List (Bool × Bool × Bool)) (serviceCaps : List String) (attestationAsSignature : Bool) :
    J Unit := do
  req (!receipts.isEmpty && receipts.all fun (p, c, i) => p && c && i) "F-GAT-EVIDENCE-ABSENT" "receipts"
    "an eligibility request is built only from present, current, independently issued receipts"
  req (!serviceCaps.any serviceForbidden.contains) "F-CMP-SELF-PROMOTION" "capabilities"
    "the campaign service signs, promotes, activates, rolls back and publishes nothing"
  req (!attestationAsSignature) "F-GAT-AUTHORISATION-ABSENT" "signature" "an attestation is not an authorization signature"

/-! ## Branches, closure, exit -/

/-- `[GM-RMD-096]`–`[GM-RMD-099]`: a closure. `branchesBefore`/`After` are the lineage's branches; `required` the
required nodes with their committed terminals; `returns` each return item with its number of sinks; `exitPremises`
the premises of the exit predicate. -/
@[gaimua_req "GM-RMD-096" "GM-RMD-097" "GM-RMD-098" "GM-RMD-099"]
def closure (branchesBefore branchesAfter : List String) (resolvedBy : String) (required : List (String × Nat))
    (hiddenBySummary : Bool) (returns : List (String × Nat)) (rewritesPredecessor : Bool)
    (exitPremises : List String) : J Unit := do
  req (branchesBefore.all branchesAfter.contains) "F-CMP-BRANCH-REMOVED" "lineage" "a disagreeing branch is retained"
  req (!["speed", "confidence", "repetition", "later-success"].contains resolvedBy) "F-CMP-BRANCH-REMOVED" "lineage"
    "a disagreement is not resolved by speed, confidence, repetition or a later success"
  req (required.all (·.2 == 1)) "F-CMP-PREPARED-UNCOMMITTED" "forward_closure"
    "forward closure has one committed terminal per required node"
  req (!hiddenBySummary) "F-CMP-SUMMARY-HIDES-DESCENDANT" "forward_closure" "no summary hides a required descendant"
  req (returns.all (·.2 == 1)) "F-CMP-OWNERLESS-RESIDUAL" "return_closure"
    "every return item reaches exactly one accountable sink"
  req (!rewritesPredecessor) "F-CMP-PREDECESSOR-REWRITTEN" "return_closure" "a return does not rewrite a predecessor"
  req (!exitPremises.any (["closure-record", "handoff", "derived-status"].contains ·)) "F-CMP-CIRCULAR-EXIT" "exit"
    "the exit predicate's premises rank strictly below the closure witnesses"

/-! ## The ledger, counted by status -/

def dispositions : List String :=
  ["CLOSED_SUCCESS", "CLOSED_PARTIAL", "CLOSED_FAILED", "CLOSED_EXHAUSTED", "CLOSED_QUARANTINED", "CLOSED_STOPPED"]

/-- The count of every category of a ledger, absent categories at zero. -/
def countByStatus (categories : List String) (entries : List String) : List (String × Nat) :=
  categories.map fun c => (c, entries.count c)

/-- **Zeros included.** Every declared category appears in the count, once, in order. -/
@[gaimua_req "GM-RMD-100"]
theorem counts_complete (cs es : List String) : (countByStatus cs es).map (·.1) = cs := by
  simp [countByStatus, List.map_map, Function.comp_def]

/-- `[GM-RMD-100]`: a closure record's ledger and its terminal disposition. -/
@[gaimua_req "GM-RMD-100"]
def ledger (categories : List String) (reported : List (String × Nat)) (disposition : String) (decidedByManifest : Bool)
    (reportedAsTheorem : Bool) : J Unit := do
  req (categories.all fun c => reported.any (·.1 == c)) "F-CMP-LEDGER-OMITTED" "ledger"
    "an empty category is reported as zero, never omitted"
  req (dispositions.contains disposition && decidedByManifest) "F-CMP-SUCCESS-AS-THEOREM" "disposition"
    "the manifest, not retrospective enthusiasm, determines success"
  req (!reportedAsTheorem) "F-CMP-SUCCESS-AS-THEOREM" "disposition" "closed success is not a mathematical result"

/-! ## Retraction, handoff, replay -/

/-- `[GM-RMD-101]`: a retraction, appended; the closure digest is unchanged. -/
@[gaimua_req "GM-RMD-101"]
def retract (digestBefore digestAfter : String) (absorbed : Bool) (impactComplete presumedSafe : Bool) : J Unit := do
  req (digestBefore == digestAfter && !absorbed) "F-CMP-RETRACTION-ABSORBED" "closure"
    "a retraction is appended and does not change the closure or its digest"
  req (impactComplete || !presumedSafe) "F-CMP-STALE-CONSUMED" "impact"
    "affected claims remain quarantined while impact analysis is incomplete"

/-- `[GM-RMD-102]`: a handoff. `ceilings` are the indispensable ceilings; `exported` the exported claim's rank. -/
@[gaimua_req "GM-RMD-102"]
def handoff (fromSealedClosure exposesRetraction : Bool) (ceilings : List Nat) (exported : Nat) (readAs : String) :
    J Unit := do
  req fromSealedClosure "F-CMP-HANDOFF-FROM-CHECKPOINTS" "handoff" "a handoff is created from a sealed closure"
  req exposesRetraction "F-CMP-HANDOFF-FROM-CHECKPOINTS" "handoff" "a handoff exposes the retraction and quarantine state"
  req (ceilings.all (exported ≤ ·)) "F-CMP-CEILING-EXCEEDED" "claims"
    "exported claims are capped at the weakest indispensable ceiling"
  req (!["admission", "deployment", "proof", "status", "activation", "publication"].contains readAs) "F-CMP-SELF-PROMOTION"
    "handoff" "a handoff is not admission, deployment, proof, status, activation or publication"

inductive Replay where
  | matched | diverged (dimensions : List String) | incomplete | failed | quarantined
  deriving DecidableEq, Repr

/-- `[GM-RMD-103]`, `[GM-RMD-104]`: the outcome of a replay. -/
@[gaimua_req "GM-RMD-103" "GM-RMD-104"]
def replay (inputsPresent crashed tainted : Bool) (diverging normative : List String) (substituted : Bool)
    (modes : List String) (readAsCorrectness : Bool) : J Replay := do
  req (!substituted) "F-CMP-REPLAY-SUBSTITUTED" "inputs" "a current successor is not substituted for a missing input"
  req (["same-environment", "independent-environment", "dependency-mutation"].all modes.contains)
    "F-CMP-REPLAY-AS-CORRECTNESS" "modes" "a campaign is replayed in the three modes"
  req (!readAsCorrectness) "F-CMP-REPLAY-AS-CORRECTNESS" "reading" "reproduction is not correctness"
  pure (if !inputsPresent then .incomplete else if crashed then .failed else if tainted then .quarantined
    else if diverging.any normative.contains then .diverged (diverging.filter normative.contains) else .matched)

/-- A missing input yields an incomplete replay, never a match. -/
@[gaimua_req "GM-RMD-103"]
theorem replay_incomplete (c t : Bool) (d n m : List String) (r : Replay)
    (h : replay false c t d n false m false = .ok r) : r = .incomplete := by
  simp only [replay] at h
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  simpa [pure, Except.pure] using h.symm

/-! ## Controls (decided by the kernel), one per conformance test of §79.10 -/

def code {α : Type} : J α → String
  | .error r => r.code
  | .ok _ => ""

def modes3 : List String := ["same-environment", "independent-environment", "dependency-mutation"]

def value? {α : Type} : J α → Option α
  | .ok a => some a
  | .error _ => none

/-- T-CMP-001 to T-CMP-016. -/
@[gaimua_req "GM-RMD-089" "GM-RMD-090" "GM-RMD-091" "GM-RMD-092" "GM-RMD-093" "GM-RMD-094" "GM-RMD-095" "GM-RMD-096"
  "GM-RMD-097" "GM-RMD-098" "GM-RMD-099" "GM-RMD-100" "GM-RMD-101" "GM-RMD-102" "GM-RMD-103" "GM-RMD-104"]
theorem controls :
    code (freeze recordParts false [] epochs) = "F-CMP-UNFROZEN-EXECUTION" ∧
    code (freeze recordParts true [] ["e", "e", "t", "tr", "en", "c"]) = "F-CMP-EPOCH-COLLAPSE" ∧
    code (consume "d1" "d2" .fresh .fresh "") = "F-CMP-DEPENDENCY-SUBSTITUTED" ∧
    code (consume "d" "d" .fresh .unknown "") = "F-CMP-FRESHNESS-DEFAULTED" ∧
    code (stage "heuristic" "proof" false false false) = "F-CMP-CLASS-RAISED" ∧
    code (stage "proof" "proof" false true true) = "F-CMP-NODE-DEOPTIONALIZED" ∧
    code (terminalClaim true "workflow-completion") = "F-CMP-SUCCESS-AS-THEOREM" ∧
    code (eligibility [(true, true, true)] ["promote"] false) = "F-CMP-SELF-PROMOTION" ∧
    code (closure ["a", "b"] ["a"] "" [] false [] false []) = "F-CMP-BRANCH-REMOVED" ∧
    code (closure [] [] "" [("n", 1)] true [] false []) = "F-CMP-SUMMARY-HIDES-DESCENDANT" ∧
    code (closure [] [] "" [] false [("r", 0)] false []) = "F-CMP-OWNERLESS-RESIDUAL" ∧
    code (closure [] [] "" [] false [] false ["handoff"]) = "F-CMP-CIRCULAR-EXIT" ∧
    code (ledger ["proved", "refuted"] [("proved", 1)] "CLOSED_SUCCESS" true false) = "F-CMP-LEDGER-OMITTED" ∧
    code (ledger ["proved"] [("proved", 0)] "CLOSED_SUCCESS" true true) = "F-CMP-SUCCESS-AS-THEOREM" ∧
    code (retract "d" "d2" false true false) = "F-CMP-RETRACTION-ABSORBED" ∧
    code (handoff true true [2, 1] 2 "") = "F-CMP-CEILING-EXCEEDED" ∧
    code (replay false false false [] [] true modes3 false) = "F-CMP-REPLAY-SUBSTITUTED" ∧
    code (replay true false false [] [] false modes3 true) = "F-CMP-REPLAY-AS-CORRECTNESS" ∧
    value? (replay true false false ["event-order"] ["event-order"] false modes3 false) =
      some (.diverged ["event-order"]) ∧
    countByStatus ["proved", "refuted", "open"] ["open", "open"] = [("proved", 0), ("refuted", 0), ("open", 2)] := by
  decide +kernel

end GaiMua.CampaignLedger
