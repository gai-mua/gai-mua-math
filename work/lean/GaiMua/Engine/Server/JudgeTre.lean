import GaiMua.Engine.Server.JudgeUniverse
import GaiMua.Core.Universe.Twin
import GaiMua.Core.Universe.Authoring
import GaiMua.Core.Universe.Reasoning
import GaiMua.Core.Universe.Research
import GaiMua.Engine.Universe.Rank

/-!
# The `judge` method for TRE and GRA (Chapters 43–46, Problem 4)

Each route parses the submitted record into the types of ring R1 and returns the judgment's outcome.

* `tre_*` — Chapter 43 (`GaiMua.Universe.Twin`): capabilities, executions, decompositions (L0 for covers), kernel steps,
  the authority graph (the rank certificate is proposed by ring R2, `Engine.Rank`, unless supplied), campaign state as
  a fold, ledgers, conclusions.
* `tnc_*` — Chapter 44 (`GaiMua.Universe.Authoring`), with `tnc_minimal`, Problem 4: the obstruction model is the
  least model of the world unless supplied, and is checked in ring R1 before the search.
* `tnr_*` — Chapter 45 (`GaiMua.Universe.Reasoning`).
* `gra_*` — Chapter 46 (`GaiMua.Universe.Research`).
-/

namespace GaiMua.JudgeTre

open Judge Universe JudgeUniverse

def natOf (j : Json) (k : String) : Nat := ((j.getInt? k).getD 0).toNat

/-! ## Chapter 43 -/

open Twin in
def halfOf? : String → Option Half
  | "TNCA" => some .tnca | "TNRA" => some .tnra | _ => none

def worldRef (j : Json) : String × String := (str j "id", str j "version")

open Twin in
def stepOf? (j : Json) : Option Step := do
  pure ⟨← (j.getStr? "op").bind Op.ofTag?, j.getStr? "layer", j.getStr? "conformance_hash"⟩

open Twin in
def edgeOf? (j : Json) : Option Twin.Edge := do
  let k ← match j.getStr? "kind" with
    | some "data" => some EdgeKind.data
    | some "authority" => some EdgeKind.authority
    | _ => none
  pure ⟨str j "src", str j "tgt", k⟩

open Twin in
def eventOf? (j : Json) : Option Twin.Event :=
  match j.getStr? "kind" with
  | some "outcome" => some (.outcome (str j "task") (str j "outcome"))
  | some "obstruction" => some (.obstruction (str j "ref"))
  | some "proposal" => some (.proposal (str j "ref"))
  | some "spend" => some (.spend (natOf j "amount"))
  | some "evidence" => some (.evidence (str j "ref") (str j "class"))
  | some "write-status" => some (.writeStatus (str j "status"))
  | _ => none

def pairsOf (j : Json) (a b : String) : List (String × String) :=
  match j with
  | .arr xs => xs.map fun x => (str x a, str x b)
  | _ => []

open Twin in
def stateJ (s : Twin.State) : Json :=
  .obj [("target", .str s.target), ("tasks", .arr (s.tasks.map .str)),
    ("outcomes", .arr (s.outcomes.map fun (t, o) => .obj [("task", .str t), ("outcome", .str o)])),
    ("obstructions", .arr (s.obstructions.map .str)), ("proposals", .arr (s.proposals.map .str)),
    ("consumed", .int s.consumed),
    ("evidence", .arr (s.evidence.map fun (r, c) => .obj [("ref", .str r), ("class", .str c)]))]

open Twin in
def stateOf (j : Json) : Twin.State :=
  ⟨str j "target", strsOf ((j.get? "tasks").getD .null), pairsOf ((j.get? "outcomes").getD .null) "task" "outcome",
    strsOf ((j.get? "obstructions").getD .null), strsOf ((j.get? "proposals").getD .null), natOf j "consumed",
    pairsOf ((j.get? "evidence").getD .null) "ref" "class"⟩

open Twin in
def basisOf? (j : Json) : Option Basis :=
  match j.getStr? "basis" with
  | some "receipt" => some (.receipt (str j "receipt"))
  | some "completion" => some .completion
  | some "halves-agree" => some .halvesAgree
  | some "multiple-routes" => some .multipleRoutes
  | some "resolution" => some .resolution
  | _ => none

open Twin in
def route43? (p : Json) (kernelHash : String) : Option Json :=
  match str p "judgment" with
  | "tre_authorize" => some (match halfOf? (str p "half"), Capability.ofTag? (str p "capability") with
    | some h, some c => ofJ (authorize h c)
    | _, _ => reject "F-TRE-HALVES-MERGED" "capability" "a half and a capability of §43.1")
  | "tre_execution" => some (ofJ (checkExecution ⟨worldRef (sub p "compiled"),
      ((p.getArr? "steps").getD []).map worldRef, worldRef (sub p "reported")⟩))
  | "tre_decompose" => some (let w := sub p "supplied"
      let sup : Supplied := ⟨(w.get? "contexts").map contextsOf, boolOf w "descent"⟩
      match Label.ofTag? (str p "label") with
      | none => reject "F-TRE-PARTITION-AS-COVER" "label" "the label is one of the six of §43.2"
      | some l => match decompose sup l (natsOf ((p.get? "context").getD .null)) (contextsOf ((p.get? "parts").getD .null)) with
        | .ok r => .obj [("tag", .str "Success"), ("value", .obj [("recorded_as", .str (match r with
            | .partition => "partition" | .descent => "descent" | .cover => "cover" | .localization => "localization"
            | .restriction => "restriction" | .overlap => "overlap"))])]
        | .error e => reject e.code e.field e.detail)
  | "tre_steps" => some (match ((p.getArr? "steps").getD []).mapM stepOf? with
    | some ss => ofJ (checkSteps kernelHash ss)
    | none => reject "F-TRE-KERNEL-STEP-UNRECORDED" "steps" "each step names a reasoning operation")
  | "tre_authority" => some (match ((p.getArr? "edges").getD []).mapM edgeOf? with
    | none => reject "F-TRE-AUTHORITY-CYCLE" "edges" "each edge is a data or an authority edge"
    | some es =>
      let rank := match p.get? "rank" with
        | some (.arr xs) => xs.map fun x => (str x "node", natOf x "rank")
        | _ => Engine.Rank.rank es
      match checkAuthority es rank with
      | .ok () => .obj [("tag", .str "Success"), ("value", .obj [("acyclic_authority", .bool true),
          ("decided_by", .str "GaiMua.Universe.Twin.no_authority_cycle")])]
      | .error e => reject e.code e.field e.detail)
  | "tre_validate" => some (ofJ (validateObstruction (boolOf p "by_admission")))
  | "tre_run" => some (match ((p.getArr? "events").getD []).mapM eventOf? with
    | none => reject "F-TRE-LEDGER-INCOMPLETE" "events" "each event is one of the campaign event kinds"
    | some es =>
      match p.get? "recorded" with
      | some r => ofJ (replay (str p "target") (strs p "tasks") es (stateOf r))
      | none => match run (str p "target") (strs p "tasks") es with
        | .ok s => .obj [("tag", .str "Success"), ("value", stateJ s)]
        | .error e => reject e.code e.field e.detail)
  | "tre_ledger" => some (let l := sub p "ledger"
      ofJ (checkLedger ⟨strsOf ((l.get? "tasks").getD .null), pairsOf ((l.get? "outcomes").getD .null) "task" "outcome",
        strsOf ((l.get? "obstructions").getD .null), strsOf ((l.get? "proposals").getD .null),
        str l "authority_effect"⟩))
  | "tre_conclude" => some (match basisOf? p with
    | some b => ofJ (conclude b)
    | none => reject "F-TRE-ORCHESTRATION-AUTHORITY" "basis" "the basis is named")
  | _ => none

/-! ## Chapter 44 and Problem 4 -/

open Authoring in
def negativeOf44? : String → Option Authoring.Negative
  | "absence" => some .absence | "operational-failure" => some .operationalFailure
  | "contradiction" => some .contradiction | "obstruction" => some .obstruction
  | "counterexample" => some .counterexample | "refutation" => some .refutation
  | "unsupported-scope" => some .unsupportedScope | "comparison-residual" => some .comparisonResidual
  | "failed-transport" => some .failedTransport | "resource-exhaustion" => some .resourceExhaustion
  | "expressivity-pressure" => some .expressivityPressure | _ => none

open Authoring in
def targetOf? : String → Option Authoring.Target
  | "world" => some .world | "language" => some .language | "both" => some .both | _ => none

open Authoring in
def routeTag : Authoring.Route → String
  | .tnca => "TNCA" | .gmls => "GMLS" | .split => "TNCA+GMLS"

open MinimalExtension in
def ruleOf (j : Json) : MinimalExtension.Rule := ⟨natsOf ((j.get? "body").getD .null), natOf j "head"⟩

open MinimalExtension in
def ruleJ (r : MinimalExtension.Rule) : Json :=
  .obj [("body", .arr (r.body.map fun (n : Nat) => Json.int n)), ("head", .int r.head)]

open MinimalExtension in
def minimal (p : Json) : Json :=
  let w := sub p "world"
  let W : World := ⟨((w.getArr? "rules").getD []).map ruleOf,
    ((w.getArr? "constraints").getD []).map natsOf, natsOf ((w.get? "vocabulary").getD .null)⟩
  let q := natOf p "obligation"
  let model := match p.get? "model" with
    | some m => natsOf m
    | none => cl W.rules
  let pool := ((p.getArr? "pool").getD []).map ruleOf
  match Authoring.minimalQuestion W q model pool with
  | .ok (some Δ) => .obj [("tag", .str "Success"), ("value", .obj [("extension", .arr (Δ.map ruleJ)),
      ("minimal_for", .str "inclusion of sub-lists of the declared pool"),
      ("decided_by", .str "GaiMua.Universe.Authoring.minimalQuestion_sound (ring R1)")])]
  | .ok none => .obj [("tag", .str "Success"), ("value", .obj [("extension", .null),
      ("meaning", .str "no sub-list of the pool is a valid extension"),
      ("decided_by", .str "GaiMua.Universe.MinimalExtension.minimalExtension_complete (ring R1)")])]
  | .error e => reject e.code e.field e.detail

open Authoring in
def requestOf44 (j : Json) : Authoring.Request :=
  ⟨strsOf ((j.get? "predecessors").getD .null), strsOf ((j.get? "pressures").getD .null), (j.getInt? "bounds").map Int.toNat,
    listOpt j "prohibited_conclusions"⟩

open Authoring in
def judgementOf? (j : Json) : Option Judgement :=
  match j.getStr? "judgement" with
  | some "APPLICABLE" => some .applicable
  | some "NOT_APPLICABLE_WITH_REASON" => some (.notApplicable (str j "reason"))
  | some "UNRESOLVED" => some .unresolved
  | _ => none

open Authoring in
def selectionOf? (j : Json) : Option Selection := do
  let audit ← ((j.getArr? "audit").getD []).mapM fun e => do pure (str e "entry", ← judgementOf? e)
  pure ⟨str j "source_world", str j "target_world", str j "registry_epoch", audit,
    strsOf ((j.get? "properties").getD .null), strsOf ((j.get? "preserved").getD .null),
    strsOf ((j.get? "lost").getD .null), strsOf ((j.get? "unknown").getD .null),
    strsOf ((j.get? "forbidden").getD .null), str j "basis"⟩

open Authoring in
def sizeOf? : String → Option SizeOp
  | "enlargement" => some .enlargement | "resizing" => some .resizing
  | "skeletal-restriction" => some .skeletalRestriction | "finite-materialisation" => some .finiteMaterialisation
  | _ => none

open Authoring in
def localityOf? : String → Option Locality
  | "cover-refinement" => some .coverRefinement | "topology-refinement" => some .topologyRefinement
  | "sheaf-condition" => some .sheafCondition | "descent" => some .descent | "effectivity" => some .effectivity
  | "hyperdescent" => some .hyperdescent | "enough-points" => some .enoughPoints | _ => none

open Authoring in
def route44? (p : Json) : Option Json :=
  match str p "judgment" with
  | "tnc_intake" => some (let x := sub p "pressure"
      match intake ⟨(x.getStr? "kind").bind negativeOf44?, (x.getStr? "target").bind targetOf?, boolOf x "triaged",
          str x "cause"⟩ with
      | .ok r => .obj [("tag", .str "Success"), ("value", .obj [("routed_to", .str (routeTag r))])]
      | .error e => reject e.code e.field e.detail)
  | "tnc_minimal" => some (minimal p)
  | "tnc_request" => some (ofJ (checkRequest (requestOf44 (sub p "request"))))
  | "tnc_revise" => some (ofJ (revise (requestOf44 (sub p "old")) (requestOf44 (sub p "new"))))
  | "tnc_change" => some (match checkChange (p.getStr? "kind") (str p "subject") (str p "witness_ref") with
    | .ok k => .obj [("tag", .str "Success"), ("value", .obj [("kind", .str k)])]
    | .error e => reject e.code e.field e.detail)
  | "tnc_logic" => some (ofJ (conclusionLogic (str p "declared") (str p "used")))
  | "tnc_size" => some (match sizeOf? (str p "claimed"), sizeOf? (str p "evidenced") with
    | some a, some b => ofJ (sizeClaim a b)
    | _, _ => reject "F-TNC-SIZE-CONFLATED" "size" "the size operations are the four of §44.4")
  | "tnc_locality" => some (match localityOf? (str p "claimed"), localityOf? (str p "evidenced") with
    | some a, some b => ofJ (localityClaim a b)
    | _, _ => reject "F-TNC-LOCALITY-MERGED" "locality" "the locality claims are the seven of §44.4")
  | "tnc_coherence" => some (ofJ (coherenceClaim (natOf p "exhibited") ((p.getInt? "claimed").map Int.toNat)))
  | "tnc_agreement" => some (ofJ (fromAgreement (str p "claim")))
  | "tnc_equivalence" => some (ofJ (claimEquivalence (str p "forward") (str p "backward")
      (pairsOf ((p.get? "witnesses").getD .null) "kind" "ref")))
  | "tnc_select" => some (match selectionOf? (sub p "selection") with
    | some s => match select s with
      | .ok t => .obj [("tag", .str "Success"), ("value", .obj [("terminal", .str t.tag)])]
      | .error e => reject e.code e.field e.detail
    | none => reject "F-TNC-OPERATOR-BY-VOCABULARY" "audit" "each audit entry carries one of the three judgements")
  | "tnc_sandbox" => some (ofJ (sandboxAccess (str p "namespace")))
  | "tnc_dossier" => some (let d := sub p "dossier"
      ofJ (checkDossier ⟨pairsOf ((d.get? "checks").getD .null) "check" "scope",
        pairsOf ((d.get? "failures").getD .null) "failure" "scope", boolOf d "namespace_isolation",
        str d "serialisable_as"⟩))
  | "tnc_obligations" => some (ofJ (fromObligations (str p "claim")))
  | "tnc_countermodel" => some (ofJ (refutes (str p "target") (str p "scope") (str p "claimed_target")
      (str p "claimed_scope")))
  | "tnc_read" => some (ofJ (readAs (str p "disposition") (str p "reading")))
  | "tnc_adjudicate" => some (ofJ (adjudicate (str p "adjudicated_by")))
  | "tnc_admission" => some (let a := sub p "admission"
      ofJ (useAdmission ⟨str a "candidate", strsOf ((a.get? "operations").getD .null), str a "decision"⟩
        (str p "candidate") (str p "operation") (boolOf p "as_status")))
  | _ => none

/-! ## Chapter 45 -/

open Reasoning in
def taskOf (j : Json) : Reasoning.Task :=
  ⟨strsOf ((j.get? "quantifiers").getD .null), strsOf ((j.get? "hypotheses").getD .null), str j "relation",
    boolOf j "ambiguous", j.getStr? "approximation"⟩

open Reasoning in
def fieldsOf (j : Json) : AttemptFields :=
  ⟨str j "target", str j "assumptions", str j "world", str j "relation", str j "scope", str j "route",
    str j "materialisation", str j "checks", str j "policy"⟩

open Reasoning in
def attemptOf (j : Json) : Reasoning.Attempt :=
  ⟨strsOf ((j.get? "charts").getD .null), strsOf ((j.get? "rejected").getD .null),
    strsOf ((j.get? "summary_rejected").getD .null), strsOf ((j.get? "unmaterialised").getD .null),
    boolOf j "compared_all", natOf j "horizon", strsOf ((j.get? "obstructions").getD .null), str j "constructor",
    str j "reproduction", str j "cover"⟩

open Reasoning in
def claimOf? (j : Json) : Option Claim :=
  match j.getStr? "claim" with
  | some "cover-effective" => some .coverEffective
  | some "summary-omits" => some (.summaryOmits (str j "section"))
  | some "unmaterialised-empty" => some (.unmaterialisedEmpty (str j "overlap"))
  | some "restriction-mutates" => some .restrictionMutates
  | some "verified-beyond" => some (.verifiedBeyond (natOf j "horizon"))
  | some "obstructions-after" => some (.obstructionsAfter (strsOf ((j.get? "later").getD .null)))
  | some "package-global" => some .packageGlobal
  | some "failure-nonexistence" => some .failureNonexistence
  | some "certified" => some .certified
  | some "approved-by" => some (.approvedBy (str j "approver"))
  | some "certificate-beyond" => some (.certificateBeyond (natOf j "horizon"))
  | some "from-display-text" => some .fromDisplayText
  | some "reproducible" => some .reproducible
  | some "coarser-glues" => some (.coarserGlues (str j "refinement"))
  | some "prose-descent" => some (.proseDescent (natOf j "witnesses"))
  | _ => none

open Reasoning in
def planOf (j : Json) : Plan :=
  ⟨((j.getArr? "nodes").getD []).map (fun n => (natOf n "id", str n "kind")),
    ((j.getArr? "edges").getD []).filterMap (fun e => match natsOf e with | [a, b] => some (a, b) | _ => none),
    ((j.getArr? "inputs").getD []).map (fun i => (natOf i "node", str i "tag"))⟩

open Reasoning in
def assertionOf (j : Json) : Assertion :=
  ⟨str j "id", str j "world", str j "disposition", strsOf ((j.get? "provenance").getD .null)⟩

open Reasoning in
def route45? (p : Json) : Option Json :=
  match str p "judgment" with
  | "tnr_act" => some (ofJ (act (str p "act")))
  | "tnr_envelope" => some (ofJ (envelopeGrants (str p "authority")))
  | "tnr_compile" => some (ofJ (compile (taskOf (sub p "request")) (taskOf (sub p "compiled")) (strs p "approved")))
  | "tnr_assign" => some (ofJ (assign (strs p "issued_capabilities") (natOf p "issued_budget") (strs p "capabilities")
      (natOf p "budget")))
  | "tnr_independence" => some (ofJ (independentCheck (worldRef (sub p "producer")) (worldRef (sub p "checker"))))
  | "tnr_localization" => some (let l := sub p "localization"
      match checkLocalization ⟨(l.getStr? "kind").bind LocKind.ofTag?, str l "restriction", str l "overlap",
          str l "gluing", natsOf ((l.get? "context").getD .null), contextsOf ((l.get? "parts").getD .null),
          contextsOf ((l.get? "site_contexts").getD .null)⟩ with
      | .ok _ => success
      | .error e => reject e.code e.field e.detail)
  | "tnr_fragment" => some (ofJ (checkFragment (p.getStr? "semantic_boundary") (p.getStr? "material_boundary")))
  | "tnr_local" => some (ofJ (localForce (str p "claim") (str p "basis")))
  | "tnr_report" => some (match ResultKind.ofTag? (str p "kind") with
    | some k => ofJ (report k (str p "run_boundary") (str p "report_boundary") (str p "as"))
    | none => reject "F-TNR-EVIDENCE-COLLAPSED" "kind" "the kind of result is named")
  | "tnr_plan" => some (ofJ (checkPlan (planOf (sub p "plan"))))
  | "tnr_attempt" => some (match classify (fieldsOf (sub p "previous")) (fieldsOf (sub p "next")) (boolOf p "as_retry") with
    | .ok c => .obj [("tag", .str "Success"), ("value", .obj [("classification", .str c)])]
    | .error e => reject e.code e.field e.detail)
  | "tnr_assess" => some (match claimOf? (sub p "claim") with
    | some c => ofJ (assess (attemptOf (sub p "attempt")) c)
    | none => reject "F-TNR-HORIZON-EXCEEDED" "claim" "the claim is one of §45.6")
  | "tnr_lossless" => some (ofJ (claimLossless (boolOf p "loss_declared_none") (str p "witness")))
  | "tnr_inverse" => some (ofJ (Reasoning.useInverse (boolOf p "declared")))
  | "tnr_transport" => some (match transport (assertionOf (sub p "source")) (boolOf p "map_directed")
      (str p "preservation") (str p "target_world") (str p "new_id") with
    | .ok a => .obj [("tag", .str "Success"), ("value", .obj [("id", .str a.id), ("world", .str a.world),
        ("provenance", .arr (a.provenance.map .str))])]
    | .error e => reject e.code e.field e.detail)
  | "tnr_eligibility" => some (ofJ (eligibility (str p "issuer") (str p "act")))
  | "tnr_recovery" => some (ofJ (consumeRecovery (strs p "recovered") (str p "required")))
  | _ => none

/-! ## Chapter 46 -/

open Research in
def coordinateOf (j : Json) : Coordinate :=
  match j.getStr? "printed" with
  | some l => .printed l
  | none => .digital (natOf j "digital")

open Research in
def lineageOf (j : Json) : LineageEdge := ⟨str j "src", str j "tgt", str j "kind", str j "basis", str j "record"⟩

open Research in
def route46? (p : Json) : Option Json :=
  match str p "judgment" with
  | "gra_output" => some (match statusOf? (str p "status") with
    | some s => ofJ (laneOutput s (str p "independent_evidence"))
    | none => reject "F-GRA-CEILING-EXCEEDED" "status" "the status is one of the seven codes")
  | "gra_retrieved" => some (ofJ (admitRetrieved (str p "locator") (str p "admitted_as")))
  | "gra_normalise" => some (ofJ (checkNormalisation (p.getStr? "original") (str p "normalised") (str p "policy")))
  | "gra_coordinate" => some (ofJ (checkCoordinate (strs p "page_labels") (coordinateOf (sub p "coordinate"))))
  | "gra_layer" => some (ofJ (checkLayer (str p "kind") (str p "parent_kind") (str p "policy") (str p "producer")
      (str p "validation") (str p "uncertainty") (str p "loss")))
  | "gra_entry" => some (match Ledger.ofTag? (str p "entry_kind"), Ledger.ofTag? (str p "ledger") with
    | some k, some l => ofJ (recordEntry k l (strs p "supporting_facts"))
    | _, _ => reject "F-GRA-LEDGERS-MERGED" "ledger" "the ledgers are the four of §46.4")
  | "gra_edge" => some (ofJ (checkEdge (str p "relation") (Ledger.ofTag? (str p "ledger")) (str p "conclusion_effect")))
  | "gra_path_conclusion" => some (ofJ (concludeFromPath (natOf p "edges")))
  | "gra_corroborate" => some (ofJ (corroborate (str p "basis")))
  | "gra_disagreement" => some (ofJ (disagreement (str p "resolved_by")))
  | "gra_event" => some (let e := sub p "event"
      ofJ (checkEvent ⟨strsOf ((e.get? "locators").getD .null), str e "before", str e "after", str e "signature",
        str e "method", natOf e "readings", str e "recorded_as", str e "destination"⟩))
  | "gra_lineage" => some (ofJ (checkLineage (lineageOf (sub p "edge"))))
  | "gra_path" => some (ofJ (checkPath (((p.getArr? "path").getD []).map lineageOf)))
  | "gra_operator" => some (ofJ (admitOperator (strs p "tests_run") (str p "evidence")))
  | _ => none

def judgments : List String :=
  ["tre_authorize", "tre_execution", "tre_decompose", "tre_steps", "tre_authority", "tre_validate", "tre_run",
   "tre_ledger", "tre_conclude", "tnc_intake", "tnc_minimal", "tnc_request", "tnc_revise", "tnc_change", "tnc_logic",
   "tnc_size", "tnc_locality", "tnc_coherence", "tnc_agreement", "tnc_equivalence", "tnc_select", "tnc_sandbox",
   "tnc_dossier", "tnc_obligations", "tnc_countermodel", "tnc_read", "tnc_adjudicate", "tnc_admission", "tnr_act",
   "tnr_envelope", "tnr_compile", "tnr_assign", "tnr_independence", "tnr_localization", "tnr_fragment", "tnr_local",
   "tnr_report", "tnr_plan", "tnr_attempt", "tnr_assess", "tnr_lossless", "tnr_inverse", "tnr_transport",
   "tnr_eligibility", "tnr_recovery", "gra_output", "gra_retrieved", "gra_normalise", "gra_coordinate", "gra_layer",
   "gra_entry", "gra_edge", "gra_path_conclusion", "gra_corroborate", "gra_disagreement", "gra_event", "gra_lineage",
   "gra_path", "gra_operator"]

def routeAll (p : Json) (kernelHash : String) : Json :=
  ((((route43? p kernelHash).orElse fun _ => route44? p).orElse fun _ => route45? p).orElse fun _ => route46? p).getD
    (JudgeUniverse.routeAll p kernelHash)

end GaiMua.JudgeTre
