import GaiMua.Engine.Server.JudgeRounds
import GaiMua.Core.Universe.Boundary
import GaiMua.Core.Universe.Substrate
import GaiMua.Core.Universe.Floor
import GaiMua.Core.Universe.Factorization
import GaiMua.Core.Universe.Prism
import GaiMua.Engine.Universe.LimitSolver

/-!
# The `judge` method for the universe system (Part V)

Chapter 38: the judgments of `GaiMua.Universe` over the wire. Each route parses the submitted record into the types
of ring R1 and returns the judgment's outcome; a record that does not parse is rejected with the code of the clause
it fails, so a malformed record is never read as a permissive one.

* `gmu_profile`, `gmu_output` — the component profile and an output against the registered ceiling.
* `gmu_support`, `gmu_admit`, `gmu_select` — evidence, admission by an independent authority, selection under a ranking.
* `gmu_cross` — traffic across the GMUS–GMLS boundary.
* `gmu_negatives` — an interface reporting the five negatives.
* `gmu_successor`, `gmu_update` — a successor candidate from its stated axes, and an update of a recorded candidate.
* `gmu_route` — the reasoning calls of a component, each to a layer of Part IV.
* `gmu_kernel_result` — a kernel result bound to the world presented and to this kernel's conformance hash.
* `gmu_campaign`, `gmu_reenter` — a campaign entering the discovery cycle, and a candidate returning from it.

Chapter 39 (`GaiMua.Universe.Substrate`):

* `mue_value`, `mue_identity`, `mue_declaration`, `mue_operation`, `mue_proximity` — payload, identity basis, the ten
  conditions, global linear operations, relations from coordinate proximity.
* `mue_proxy`, `mue_lookup`, `mue_name` — finite proxies, the proxy cache, naming.
* `mue_signature`, `mue_conclude`, `mue_query`, `mue_complete`, `mue_invariant` — signatures and queries.
* `mue_transport`, `mue_inverse` — transport declarations and the use of an inverse.
* `mue_idempotent` — certification of an idempotent candidate `aΔ + bz`.
* `mue_sealed`, `mue_translate`, `mue_comparison`, `mue_nonequivalence` — sealed failures and non-equivalence.

Chapter 40 (`GaiMua.Universe.Floor`); the registry is the founding epoch's six kinds, extended by the successor epochs
the request names (each through `extend`):

* `gcl_value`, `gcl_claim`, `gcl_presentation`, `gcl_extend` — reduction, claims, registered kinds, successor epochs.
* `gcl_ask`, `gcl_report` — a question asked at the floor, and the report of a refusal.
* `gcl_carrier`, `gcl_finite_set`, `gcl_difference` — carriers, finite sets, the difference of two composites.
* `gcl_compare`, `gcl_answer`, `gcl_member` — the comparison of two presentations of a finite algebra over `𝔽_p`, a
  question answered across presentations, membership in `(f)`.

Chapter 41 (`GaiMua.Universe.Factorization`) and Problem 6 (`GaiMua.Universe.Limits`):

* `muf_request`, `muf_result`, `muf_derive` — pinning, class-relative results with their ceilings, derived ceilings.
* `muf_limit` — MUF-H's bounded search for a limit on a finite category; its result carries ceiling `R` and is
  class-relative.
* `limit_certify`, `limit_refute`, `colimit_certify` — the certificate checker of Problem 6 in ring R1: the solver of
  ring R2 (`Engine.LimitSolver`) proposes the certificate unless the request supplies one; the verdict is the
  checker's (`checkLimit_sound`, `checkRefutation_sound`).
* `muf_facade`, `muf_record`, `muf_rewrite`, `muf_replay` — the facade, the attempt ledger, rewrites and replay.

Chapter 42 (`GaiMua.Universe.Prism`):

* `prs_prism`, `prs_compare`, `prs_resolve`, `prs_substitute` — the prism's pairs, the exact comparison of two
  realisations on an invariant, the handling of a disagreement, substitution on agreement.
* `prs_use` — a use of a link of a given strength.
* `prs_classify`, `prs_statement`, `prs_claim` — non-equivalence records, their statement, claims drawn from them.
* `prs_failure`, `prs_nonexistence` — failures in the eight families, and nonexistence claims.
-/

namespace GaiMua.JudgeUniverse

open Judge Universe

def strsOf (j : Json) : List String := match j with
  | .arr xs => xs.filterMap fun | .str s => some s | _ => none
  | _ => []

def statusOf? (s : String) : Option Status := (Status.ofWire s).toOption

def planeOf? : String → Option Plane
  | "A" => some .A | "B" => some .B | "C" => some .C | "D" => some .D | "E" => some .E | _ => none

def profileOf? (j : Json) : Option Profile := do
  let c ← (j.getStr? "component_id").bind Component.ofTag?
  let pl ← (j.getStr? "plane").bind planeOf?
  let ceil ← ((j.getArr? "epistemic_ceiling").getD []).mapM fun | .str s => statusOf? s | _ => none
  pure ⟨c, pl, ceil, strsOf ((j.get? "permitted_output_kinds").getD .null), strsOf ((j.get? "forbidden_acts").getD .null),
    strsOf ((j.get? "boundary_contracts").getD .null)⟩

def malformed (code field : String) : Json := reject code field "the record does not have the shape of §38.8"

def profile (p : Json) : Json :=
  match profileOf? (sub p "profile") with
  | some pr => ofJ (checkProfile pr)
  | none => malformed "F-GMU-CEILING-EXCEEDED" "profile"

def output (p : Json) : Json :=
  match profileOf? (sub p "profile") with
  | none => malformed "F-GMU-CEILING-EXCEEDED" "profile"
  | some pr =>
    match p.getStr? "status" with
    | none => ofJ (admitOutput pr (str p "kind") none)
    | some s => match statusOf? s with
      | some st => ofJ (admitOutput pr (str p "kind") (some st))
      | none => reject "F-GMU-CEILING-EXCEEDED" "status" "the status is not one of the seven codes"

def supportOf? (j : Json) : Option Support :=
  match j.getStr? "kind" with
  | some "receipt" => some (.receipt ((j.getStr? "authority").getD "") ((j.getStr? "ref").getD ""))
  | some "agreement" => some (.agreement (strsOf ((j.get? "components").getD .null)))
  | some "routing" => some .routing
  | some "workflow" => some .workflow
  | some "score" => some (.score ((j.getStr? "score_kind").getD "similarity"))
  | some "analogy" => some .analogy
  | some "component-name" => some .componentName
  | some "diagram-shape" => some .diagramShape
  | _ => none

def support (p : Json) : Json :=
  match ((p.getArr? "supports").getD []).mapM supportOf? with
  | some ss => ofJ (satisfy ss)
  | none => reject "F-GMU-ORCHESTRATION-AUTHORITY" "supports" "a support is a receipt or one of the named non-evidence kinds"

def admit (p : Json) : Json := ofJ (admitBy (str p "admitted_by"))

def select (p : Json) : Json :=
  let adm := strs p "admissible"
  let rk := ((p.getArr? "ranking").getD []).filterMap fun j =>
    match j.getStr? "option", j.getInt? "rank" with
    | some o, some n => some (o, n)
    | _, _ => none
  match Universe.select adm (str p "chosen") with
  | .error e => reject e.code e.field e.detail
  | .ok () => .obj [("tag", .str "Success"), ("value", .obj [("best", match best adm rk with
      | some b => .str b
      | none => .null)])]

def sideOf? : String → Option Side
  | "universe" => some .universe | "language" => some .language | _ => none

def crossingOf? (j : Json) : Option Crossing :=
  match j.getStr? "kind" with
  | some "artifact" => some (.artifact ((j.getStr? "artifact_kind").getD "") ((j.getStr? "contract").getD ""))
  | some "deficit-to-probe" => some (.deficitToProbe ((j.getStr? "method").getD ""))
  | some "internal-call" => some (.internalCall ((j.getStr? "procedure").getD ""))
  | _ => none

def crossRoute (p : Json) : Json :=
  match (p.getStr? "from").bind sideOf?, crossingOf? (sub p "crossing") with
  | some s, some x => ofJ (cross s (strs p "contracts") x)
  | _, _ => reject "F-GMU-BOUNDARY-BYPASS" "crossing" "a crossing names its side and is a typed artifact"

def negativeOf? (s : String) : Option Negative := Negative.all.find? (·.tag == s)

def negatives (p : Json) : Json :=
  let entry : Json → Option (Negative × String) := fun j =>
    match (j.getStr? "negative").bind negativeOf?, j.getStr? "value" with
    | some n, some v => some (n, v)
    | _, _ => none
  match ((p.getArr? "report").getD []).mapM entry with
  | some rep => ofJ (interfaceOk rep)
  | none => reject "F-GMU-NEGATIVE-COLLAPSED" "report" "each entry names one of the five negatives and its value"

def dispositionOf? (j : Json) : Option Disposition :=
  match j.getStr? "tag" with
  | some "Set" => some (.set ((j.getStr? "value").getD ""))
  | some "ExplicitNone" => some .explicitNone
  | some t => (negativeOf? t).map .negative
  | none => none

def dispositionJ : Disposition → Json
  | .set v => .obj [("tag", .str "Set"), ("value", .str v)]
  | .explicitNone => .obj [("tag", .str "ExplicitNone")]
  | .negative n => .obj [("tag", .str n.tag)]

def rawAxisOf? (j : Json) : Option RawAxis := do
  let i ← j.getStr? "axis_id"
  match j.get? "disposition", j.getStr? "inherited_from" with
  | some d, _ => pure (.stated ⟨i, ← dispositionOf? d, (j.getStr? "witness_ref").getD ""⟩)
  | none, some src => pure (.inherited i src)
  | none, none => pure (.absent i)

def axisJ (a : Axis) : Json :=
  .obj [("axis_id", .str a.id), ("disposition", dispositionJ a.disposition), ("witness_ref", .str a.witness)]

def candidateOf? (j : Json) : Option Candidate := do
  let axes ← ((j.getArr? "axes").getD []).mapM fun a => do
    match ← rawAxisOf? a with
    | .stated x => pure x
    | _ => none
  pure ⟨← j.getStr? "lineage", (← j.getInt? "version").toNat, (j.getInt? "predecessor").map Int.toNat, axes⟩

def candidateJ (c : Candidate) : Json :=
  .obj [("lineage", .str c.lineage), ("version", .int c.version),
    ("predecessor", match c.predecessor with | some v => .int v | none => .null), ("axes", .arr (c.axes.map axisJ))]

def successorRoute (p : Json) : Json :=
  match candidateOf? (sub p "predecessor"), ((p.getArr? "axes").getD []).mapM rawAxisOf? with
  | some pred, some raw =>
    match successor pred (strs p "required") raw with
    | .ok c => .obj [("tag", .str "Success"), ("value", candidateJ c)]
    | .error e => reject e.code e.field e.detail
  | _, _ => reject "F-GMU-AXIS-ABSENT" "axes" "every axis names its identifier"

def update (p : Json) : Json :=
  match candidateOf? (sub p "old"), candidateOf? (sub p "new") with
  | some o, some n => ofJ (checkUpdate o n)
  | _, _ => reject "F-GMU-AXIS-ABSENT" "axes" "a recorded candidate has every axis explicit"

def callOf? (j : Json) : Option (Op × Impl) := do
  let o ← (j.getStr? "op").bind Op.ofTag?
  match j.getStr? "layer", j.getStr? "routine" with
  | some l, _ => pure (o, .kernel l)
  | none, some r => pure (o, .localRoutine r)
  | none, none => none

def routeCalls (p : Json) : Json :=
  match ((p.getArr? "calls").getD []).mapM callOf? with
  | some cs => ofJ (checkConfig cs)
  | none => reject "F-GMU-SECOND-KERNEL" "calls" "each call names a reasoning operation and a layer of Part IV"

def contextsOf (j : Json) : List (List Nat) := match j with
  | .arr cs => cs.filterMap fun
    | .arr xs => xs.mapM fun | .int n => if n ≥ 0 then some n.toNat else none | _ => none
    | _ => none
  | _ => []

def kernelResult (p : Json) (kernelHash : String) : Json :=
  let w := sub p "presented"
  let r := sub p "result"
  let pres : Presented := ⟨str w "world", str w "version", contextsOf ((w.get? "contexts").getD .null)⟩
  let kr : KernelResult := ⟨r.getStr? "world", r.getStr? "version", r.getStr? "conformance_hash", r.getStr? "licence",
    (match r.get? "verdict" with | some (.bool b) => b | _ => false), (r.get? "support").map contextsOf⟩
  ofJ (bindResult pres kernelHash kr)

def campaign (p : Json) : Json :=
  let c := sub p "campaign"
  let fs := ((c.getArr? "failures").getD []).map fun f => ((f.getStr? "code").getD "", (f.getStr? "location").getD "")
  ofJ (enterCycle ⟨str c "campaign_id", strsOf ((c.get? "ledger").getD .null), fs⟩)

def reenterRoute (p : Json) : Json :=
  match p.getStr? "path" with
  | some "admission" => ofJ (reenter (.viaAdmission (sub p "candidate") (strs p "passed")))
  | _ => ofJ (reenter (.direct (sub p "candidate")))

/-! ## Chapter 39 -/

open Substrate in
def relationOf? (s : String) : Option Relation :=
  [Relation.equality, .isomorphism, .equivalence, .homotopy, .comparison].find? (·.tag == s)

open Substrate in
def identityOf? (j : Json) : Option IdentityBasis :=
  match j.getStr? "basis" with
  | some "exact-theorem" => some (.exactTheorem ((j.getStr? "receipt").getD ""))
  | some "embedding-proximity" => some .embeddingProximity
  | some "label-agreement" => some .labelAgreement
  | some "retrieval-frequency" => some .retrievalFrequency
  | some "model-confidence" => some .modelConfidence
  | _ => none

open Substrate in
def keyOf (j : Json) : ProxyKey :=
  ⟨str j "ambient_world_ref", strsOf ((j.get? "selected_vertices").getD .null),
    strsOf ((j.get? "selected_arrows").getD .null), str j "selection_policy"⟩

open Substrate in
def proxyOf (j : Json) : Proxy :=
  ⟨keyOf j, str j "realisation_target", str j "proxy_designation", str j "general_object_claim"⟩

open Substrate in
def queryOf (j : Json) : Query :=
  match j.getStr? "object_id" with
  | some o => .object (str j "ambient_world_ref") o
  | none => .proxy (keyOf j)

open Substrate in
def mueLookup (p : Json) : Json :=
  let cache : Cache Json := ((p.getArr? "cache").getD []).map fun e => (keyOf (sub e "proxy"), sub e "result")
  match lookup cache (queryOf (sub p "query")) with
  | .ok r => .obj [("tag", .str "Success"), ("value", r)]
  | .error e => reject e.code e.field e.detail

open Substrate in
def sigAxisOf? : String → Option SigAxis
  | "geometric" => some .geometric
  | "cohomological" => some .cohomological
  | "representation" => some .representation
  | _ => none

def boolOf (j : Json) (k : String) : Bool := match j.get? k with
  | some (.bool b) => b
  | _ => false

open Substrate in
def signature (p : Json) : Json :=
  let s := sub p "signature"
  match (s.getStr? "axis").bind sigAxisOf? with
  | none => reject "F-MUE-SIGNATURE-AXES-MERGED" "axis" "a signature value is recorded on its axis"
  | some ax => ofJ (checkSignature ⟨ax, str s "quantity", boolOf s "intrinsic", str s "source", str s "method"⟩)

open Substrate in
def conclusionOf? (j : Json) : Option Conclusion :=
  match j.getStr? "from" with
  | some "theorem" => some (.fromTheorem ((j.getStr? "receipt").getD ""))
  | some "observations" => some (.fromObservations ((j.getInt? "count").getD 0).toNat)
  | some "equal-values" => some (.fromEqualValues ((j.getStr? "values").getD "values"))
  | some "similar-signatures" => some .fromSimilarSignatures
  | _ => none

def listOpt (j : Json) (k : String) : Option (List String) :=
  match j.get? k with
  | some (.arr _) => some (strsOf ((j.get? k).getD .null))
  | _ => none

open Substrate in
def directionOf? : Option String → Option Direction
  | some "Forward" => some .forward
  | some "Reverse" => some .reverse
  | _ => none

open Substrate in
def transportOf (j : Json) : Transport :=
  ⟨listOpt j "capabilities", directionOf? (j.getStr? "direction"), listOpt j "preserved", listOpt j "lost",
   listOpt j "unknown", listOpt j "forbidden_operations", j.getStr? "inverse" == some "Declared"⟩

open Substrate in
def idempotentRoute (p : Json) : Json :=
  match (p.get? "a").bind JudgeContracts.ratOf?, (p.get? "b").bind JudgeContracts.ratOf? with
  | some a, some b =>
    let n := ((p.getInt? "n").getD 2).toNat
    match certify ⟨n, JudgeLayers.matOf (JudgeLayers.field p "delta"), JudgeLayers.matOf (JudgeLayers.field p "zed"), a, b,
      str p "producer", str p "certifier"⟩ with
    | .ok () => .obj [("tag", .str "Success"), ("value", .obj [("idempotent", .str (if a == 0 then "0" else "Δ")),
        ("certified_by", .str (str p "certifier")), ("decided_by", .str "GaiMua.Universe.Substrate.certify_canon022")])]
    | .error e => reject e.code e.field e.detail
  | _, _ => reject "F-MOT-APPROX-PROJECTOR" "coefficient_profile" "a and b are exact rationals"

open Substrate in
def sealedOf? (s : String) : Option Sealed := Sealed.all.find? (·.tag == s)

open Substrate in
def sealedRoute (p : Json) : Json :=
  let entry : Json → Option (Sealed × String) := fun j =>
    match (j.getStr? "failure").bind sealedOf?, j.getStr? "value" with
    | some n, some v => some (n, v)
    | _, _ => none
  match ((p.getArr? "report").getD []).mapM entry with
  | some rep => ofJ (sealedInterface rep)
  | none => reject "F-MUE-FAILURE-TRANSLATED" "report" "each entry names one of the seven sealed failures and its value"

open Substrate in
def implicationOf? (j : Json) : Option Implication :=
  match j with
  | .obj _ => some ⟨str j "component", boolOf j "exact", str j "scope", str j "receipt"⟩
  | _ => none

open Substrate in
def route39? (p : Json) : Option Json :=
  match str p "judgment" with
  | "mue_value" => some (ofJ (admitValue (str p "kind")))
  | "mue_identity" => some (match identityOf? p with
    | some b => ofJ (identityBasis b)
    | none => reject "F-MUE-IDENTITY-FROM-PROXIMITY" "basis" "the basis of an identity claim is named")
  | "mue_declaration" => some (ofJ (checkDeclaration (strs p "conditions")))
  | "mue_operation" => some (ofJ (operation (str p "operation")))
  | "mue_proximity" => some (match relationOf? (str p "relation") with
    | some r => ofJ (fromProximity r)
    | none => reject "F-MUE-FLATTENED" "relation" "the relation is one of the five of §39.1")
  | "mue_proxy" => some (ofJ (checkProxy (proxyOf (sub p "proxy"))))
  | "mue_lookup" => some (mueLookup p)
  | "mue_name" => some (ofJ (nameProxy (str p "name")))
  | "mue_signature" => some (signature p)
  | "mue_conclude" => some (match conclusionOf? p with
    | some c => ofJ (conclude c)
    | none => reject "F-MUE-SIMILARITY-AS-IDENTITY" "basis" "the basis of the conclusion is named")
  | "mue_query" => some (ofJ (checkQuery (str p "aspect")))
  | "mue_complete" => some (ofJ (presentComplete (strs p "required") (strs p "covered")))
  | "mue_invariant" => some (ofJ (callInvariant (p.getStr? "validation_receipt")))
  | "mue_transport" => some (ofJ (checkTransport (transportOf (sub p "transport"))))
  | "mue_inverse" => some (ofJ (useInverse (transportOf (sub p "transport"))))
  | "mue_idempotent" => some (idempotentRoute p)
  | "mue_sealed" => some (sealedRoute p)
  | "mue_translate" => some (match sealedOf? (str p "from"), sealedOf? (str p "to") with
    | some a, some b => ofJ (translate a b)
    | _, _ => reject "F-MUE-FAILURE-TRANSLATED" "failure" "the failures are sealed values")
  | "mue_comparison" => some (ofJ (checkComparison (listOpt p "non_collapse")))
  | "mue_nonequivalence" => some (ofJ (nonEquivalence (str p "component") (implicationOf? (sub p "implication"))))
  | _ => none

def judgments39 : List String :=
  ["mue_value", "mue_identity", "mue_declaration", "mue_operation", "mue_proximity", "mue_proxy", "mue_lookup",
   "mue_name", "mue_signature", "mue_conclude", "mue_query", "mue_complete", "mue_invariant", "mue_transport",
   "mue_inverse", "mue_idempotent", "mue_sealed", "mue_translate", "mue_comparison", "mue_nonequivalence"]

/-! ## Chapter 40 -/

open Floor in
def kindListOf (j : Json) : List (String × List String) :=
  ((j.getArr? "added").getD []).map fun k => (str k "kind", strsOf ((k.get? "questions").getD .null))

open Floor in
/-- The founding registry, extended by each successor epoch the request names; a refused extension is reported. -/
def registryOf (p : Json) : Identity.J Registry :=
  ((p.getArr? "successors").getD []).foldlM (fun reg e => extend reg (str e "epoch") (str e "successor") (kindListOf e))
    [(foundingEpoch, founding)]

open Floor in
def presentationOf (j : Json) : Presentation :=
  ⟨str j "kind", str j "base", ((j.getInt? "size").getD 0).toNat, str j "normal_form",
    strsOf ((j.get? "verified_on_construction").getD .null), (j.getStr? "epoch_id").getD foundingEpoch⟩

def withRegistry (p : Json) (k : Floor.Registry → Json) : Json :=
  match registryOf p with
  | .ok reg => k reg
  | .error e => reject e.code e.field e.detail

open Floor in
def carrierOf (j : Json) : Carrier :=
  let s := sub j "size"
  let size : Option Size := match s.getInt? "finite_set", s.getInt? "finite_dimensional", s.getStr? "tag" with
    | some n, _, _ => some (.finiteSet n.toNat (str s "scope"))
    | none, some d, _ => some (.finiteDimensional d.toNat (str s "scope"))
    | none, none, some "unbounded" => some .unbounded
    | _, _, _ => none
  ⟨str j "kind", str j "coefficients", size⟩

def natsOf (j : Json) : List Nat := match j with
  | .arr xs => xs.filterMap fun | .int n => if n ≥ 0 then some n.toNat else none | _ => none
  | _ => []

open Floor in
def quotientOf (j : Json) : QuotientAlgebra := ⟨((j.getInt? "p").getD 0).toNat, natsOf ((j.get? "f").getD .null)⟩

open Floor in
def tableOf (j : Json) : TableAlgebra :=
  ⟨((j.getInt? "p").getD 0).toNat, ((j.getInt? "n").getD 0).toNat, natsOf ((j.get? "one").getD .null),
    ((j.getArr? "table").getD []).map fun row => match row with
      | .arr es => es.map natsOf
      | _ => []⟩

open Floor in
def route40? (p : Json) : Option Json :=
  match str p "judgment" with
  | "gcl_value" => some (withRegistry p fun reg =>
      ofJ (Floor.admitValue reg ((p.get? "reduction").map presentationOf)))
  | "gcl_claim" => some (withRegistry p fun reg =>
      ofJ (claim reg (match p.get? "presented" with
        | some j => .presented (presentationOf j)
        | none => .named (str p "named"))))
  | "gcl_presentation" => some (withRegistry p fun reg => ofJ (checkPresentation reg (presentationOf (sub p "presentation"))))
  | "gcl_extend" => some (withRegistry p fun reg =>
      match extend reg (str p "epoch") (str p "successor") (kindListOf p) with
      | .ok r => .obj [("tag", .str "Success"), ("value", .obj [("epochs", .arr (r.map (.str ·.1)))])]
      | .error e => reject e.code e.field e.detail)
  | "gcl_ask" => some (withRegistry p fun reg =>
      ofJ (ask reg ((p.getInt? "envelope").getD 0).toNat (presentationOf (sub p "presentation")) (str p "question")))
  | "gcl_report" => some (ofJ (checkReport (str p "returned") (str p "reported")))
  | "gcl_carrier" => some (ofJ (checkCarrier (carrierOf (sub p "carrier"))))
  | "gcl_finite_set" => some (match asFiniteSet (carrierOf (sub p "carrier")) with
    | .ok n => .obj [("tag", .str "Success"), ("value", .obj [("cardinality", .int n)])]
    | .error e => reject e.code e.field e.detail)
  | "gcl_difference" => some (ofJ (retainDifference (JudgeLayers.matOf (JudgeLayers.field p "left"))
      (JudgeLayers.matOf (JudgeLayers.field p "right")) ((p.get? "recorded").map JudgeLayers.matOf)))
  | "gcl_compare" => some (match verifyComparison (quotientOf (sub p "left")) (tableOf (sub p "right"))
      (natsOf ((p.get? "image").getD .null)) with
    | .ok s => .obj [("tag", .str "Success"), ("value", .obj [("strength", .str s.tag), ("verified", .bool true),
        ("decided_by", .str "GaiMua.Universe.Floor.verifyComparison_sound")])]
    | .error e => reject e.code e.field e.detail)
  | "gcl_answer" => some (ofJ (answerFor (str p "asked") (str p "computed_on")
      (((p.getArr? "verified").getD []).filterMap fun
        | .arr [.str a, .str b] => some (a, b)
        | _ => none)))
  | "gcl_member" => some (let A := quotientOf (sub p "algebra")
      if A.lawful then .obj [("tag", .str "Success"), ("value", .obj [("zero", .bool (A.isZero (natsOf ((p.get? "element").getD .null))))])]
      else reject "F-GCL-KIND-UNREGISTERED" "algebra" "a finitely presented algebra over a prime field, f monic")
  | _ => none

def judgments40 : List String :=
  ["gcl_value", "gcl_claim", "gcl_presentation", "gcl_extend", "gcl_ask", "gcl_report", "gcl_carrier", "gcl_finite_set",
   "gcl_difference", "gcl_compare", "gcl_answer", "gcl_member"]

/-! ## Chapter 41 and Problem 6 -/

open Factorization in
def requestOf (p : Json) : Request :=
  let r := sub p "request"
  ⟨(r.get? "subject").map presentationOf, r.getStr? "coefficient_profile", r.getStr? "competitor_class",
    r.getStr? "identity_strength", (r.getInt? "resource_bound").map Int.toNat, listOpt r "constraints"⟩

open Factorization in
def resultOf (j : Json) : Identity.J Result := do
  let o ← Outcome.ofWire (str j "outcome")
  let ceiling ← match j.getStr? "non_promotion_ceiling" with
    | none => pure none
    | some c => match statusOf? c with
      | some s => pure (some s)
      | none => Identity.refuse "F-MUF-CEILING-ABSENT" "non_promotion_ceiling" "the ceiling is one of the seven codes"
  let covered := match (j.get? "class_covered") with
    | some (.arr [.int k, .int n]) => some (k.toNat, n.toNat)
    | _ => none
  let ws := ((j.getArr? "witnesses").getD []).map fun w => (str w "competitor", str w "witness")
  pure ⟨o, str j "method", ws, j.getStr? "obstruction", covered, str j "scope", ceiling, boolOf j "is_universal"⟩

def diagramOf (j : Json) : Limits.Diagram :=
  ⟨natsOf ((j.get? "nodes").getD .null), ((j.getArr? "edges").getD []).filterMap fun e => match natsOf e with
    | [i, k, a] => some (i, k, a)
    | _ => none⟩

def withCategory (p : Json) (k : Category.FinCat → Json) : Json :=
  match Category.ofJson (sub p "category") with
  | .ok c => k c
  | .error e => reject e.code e.field e.detail

def coneJ (c : Nat × List Nat) : Json := .obj [("apex", .int c.1), ("legs", .arr (c.2.map fun (n : Nat) => Json.int n))]

def certOf (j : Json) : Limits.Certificate :=
  ((j.getArr? "certificate").getD []).filterMap fun e =>
    match (e.getInt? "apex"), (e.getInt? "witness") with
    | some x, some u => some ((x.toNat, natsOf ((e.get? "legs").getD .null)), u.toNat)
    | _, _ => none

def certJ (c : Limits.Certificate) : Json :=
  .arr (c.map fun ((x, ls), u) => .obj [("apex", .int x), ("legs", .arr (ls.map fun (n : Nat) => Json.int n)), ("witness", .int u)])

def limitSearch (p : Json) : Json := withCategory p fun C =>
  let D := diagramOf (sub p "diagram")
  let L := ((p.getInt? "apex").getD 0).toNat
  let π := natsOf ((p.get? "legs").getD .null)
  let (o, ws, c, k, n) := Factorization.searchLimit C D L π ((p.getInt? "bound").getD 0).toNat
  .obj [("tag", .str "Success"), ("value", .obj [("outcome", .str o.tag), ("witnesses", certJ ws),
    ("obstruction", match c with | some c => coneJ c | none => .null), ("class_covered", .arr [.int k, .int n]),
    ("scope", .str "the cones over the diagram, enumerated (GaiMua.Universe.Limits.mem_cones)"),
    ("non_promotion_ceiling", .str "R"), ("is_universal", .bool false), ("method", .str "bounded-search")])]

def limitCertify (p : Json) (op : Bool) : Json := withCategory p fun C0 =>
  let D0 := diagramOf (sub p "diagram")
  let C := if op then Limits.FinCat.op C0 else C0
  let D := if op then Limits.Diagram.op D0 else D0
  let L := ((p.getInt? "apex").getD 0).toNat
  let π := natsOf ((p.get? "legs").getD .null)
  let cert := if (p.get? "certificate").isSome then certOf p else Engine.LimitSolver.solve C D L π
  match Limits.checkLimit C D L π cert with
  | .ok () => .obj [("tag", .str "Success"), ("value", .obj [
      ("statement", .str (if op then "IsColimit" else "IsLimit")), ("competitors", .int (Limits.cones C D).length),
      ("certificate", certJ cert),
      ("decided_by", .str (if op then "GaiMua.Universe.Limits.checkLimit_sound, isColimit_iff (ring R1)"
        else "GaiMua.Universe.Limits.checkLimit_sound (ring R1)"))])]
  | .error e => reject e.code e.field e.detail

def limitRefute (p : Json) : Json := withCategory p fun C =>
  let D := diagramOf (sub p "diagram")
  let L := ((p.getInt? "apex").getD 0).toNat
  let π := natsOf ((p.get? "legs").getD .null)
  let comp := match p.get? "competitor" with
    | some c => some (((c.getInt? "apex").getD 0).toNat, natsOf ((c.get? "legs").getD .null))
    | none => Engine.LimitSolver.refute C D L π
  match comp with
  | none => .obj [("tag", .str "Unknown"), ("reason", .str "the search of ring R2 found no refuting competitor")]
  | some (X, ls) => match Limits.checkRefutation C D L π X ls with
    | .ok () => .obj [("tag", .str "Success"), ("value", .obj [("statement", .str "not IsLimit"),
        ("competitor", coneJ (X, ls)), ("mediating", .int (Limits.solutions C L π X ls).length),
        ("decided_by", .str "GaiMua.Universe.Limits.checkRefutation_sound (ring R1)")])]
    | .error e => reject e.code e.field e.detail

open Factorization in
def dispositionOf41? (s : String) : Option Factorization.Disposition := Disposition.all.find? (·.tag == s)

open Factorization in
def attemptOf (j : Json) : Option Attempt := do
  pure ⟨str j "attempt_id", str j "request", str j "proxy_version", ← dispositionOf41? (str j "disposition"),
    str j "witness_scope", str j "claimed_scope", str j "proposer", str j "solver", str j "certifier"⟩

open Factorization in
def ledgerOf (p : Json) : Option Ledger := do
  let as ← ((p.getArr? "ledger").getD []).mapM attemptOf
  pure ⟨as, []⟩

open Factorization in
def route41? (p : Json) : Option Json :=
  match str p "judgment" with
  | "muf_request" => some (withRegistry p fun reg => ofJ (checkRequest reg (requestOf p)))
  | "muf_result" => some (match resultOf (sub p "result") with
    | .ok r => ofJ (checkResult (str p "competitor_class") ((p.getInt? "class_size").getD 0).toNat r)
    | .error e => reject e.code e.field e.detail)
  | "muf_derive" => some (match (strs p "antecedents").mapM statusOf?, statusOf? (str p "claimed") with
    | some as, some c => ofJ (derive as c)
    | _, _ => reject "F-MUF-CEILING-DROPPED" "non_promotion_ceiling" "the ceilings are status codes")
  | "muf_limit" => some (limitSearch p)
  | "limit_certify" => some (limitCertify p false)
  | "colimit_certify" => some (limitCertify p true)
  | "limit_refute" => some (limitRefute p)
  | "muf_facade" => some (let f := sub p "facade"
      ofJ (checkFacade ⟨str f "proxy", str f "endomorphism", str f "equality", str f "check",
        JudgeLayers.matOf (JudgeLayers.field f "matrix"), ((f.getInt? "dim").getD 0).toNat, str f "inference"⟩))
  | "muf_record" => some (match ledgerOf p, attemptOf (sub p "attempt") with
    | some l, some a => match record l a with
      | .ok l' => .obj [("tag", .str "Success"), ("value", .obj [("attempts", .int l'.attempts.length)])]
      | .error e => reject e.code e.field e.detail
    | _, _ => reject "F-MUF-ATTEMPT-REWRITTEN" "attempt" "an attempt names one of the seven dispositions")
  | "muf_rewrite" => some (match dispositionOf41? (str p "from"), dispositionOf41? (str p "to") with
    | some a, some b => ofJ (rewrite a b)
    | _, _ => reject "F-MUF-ATTEMPT-REWRITTEN" "disposition" "the dispositions are the seven of §41.6")
  | "muf_replay" => some (match ledgerOf p, dispositionOf41? (str p "disposition") with
    | some l, some d => match replay l (str p "attempt_id") d with
      | .ok (l', div) => .obj [("tag", .str "Success"), ("value", .obj [("diverged", .bool div),
          ("attempts", .int l'.attempts.length), ("divergences", .int l'.divergences.length)])]
      | .error e => reject e.code e.field e.detail
    | _, _ => reject "F-MUF-ATTEMPT-REWRITTEN" "disposition" "the dispositions are the seven of §41.6")
  | _ => none

def judgments41 : List String :=
  ["muf_request", "muf_result", "muf_derive", "muf_limit", "limit_certify", "colimit_certify", "limit_refute",
   "muf_facade", "muf_record", "muf_rewrite", "muf_replay"]

/-! ## Chapter 42 -/

open Prism in
def prsOutcomeOf? : String → Option Prism.Outcome
  | "Agreement" => some .agreement
  | "NonEquivalence" => some .nonEquivalence
  | "Indeterminate" => some .indeterminate
  | _ => none

open Prism in
def recordOf? (j : Json) : Option Prism.Record := do
  pure ⟨str j "left", str j "right", boolOf j "performed", str j "reason", strsOf ((j.get? "invariants").getD .null),
    j.getStr? "range", ← prsOutcomeOf? (str j "outcome"), ← Strength.ofTag? (str j "strength"), j.getStr? "witness"⟩

def ratsOf (j : Json) : List Rat := match j with
  | .arr xs => xs.filterMap JudgeContracts.ratOf?
  | _ => []

open Prism in
def useOf? (j : Json) : Option Use :=
  match j.getStr? "kind" with
  | some "substitute" => some .substitute
  | some "transport" => some (.transport (str j "witness"))
  | some "compare" => some (.compare (str j "invariant"))
  | some "juxtapose" => some .juxtapose
  | _ => none

open Prism in
def nonEqOf (j : Json) : NonEquivalence :=
  ⟨str j "relation", (j.getStr? "level").bind Strength.ofTag?, str j "world", str j "object_class", str j "scope",
    str j "observable", j.getStr? "preservation", strsOf ((j.get? "failing_observations").getD .null),
    strsOf ((j.get? "step_evidence").getD .null), strsOf ((j.get? "does_not_establish").getD .null), str j "location"⟩

open Prism in
def route42? (p : Json) : Option Json :=
  match str p "judgment" with
  | "prs_prism" => some (match ((p.getArr? "records").getD []).mapM recordOf? with
    | some rs => ofJ (checkPrism (strs p "realisations") rs)
    | none => reject "F-PRS-PAIR-UNRECORDED" "records" "each record names its outcome and a strength of the ladder")
  | "prs_compare" => some (match compare ((p.getInt? "range").getD 0).toNat (ratsOf (JudgeLayers.field p "left"))
      (ratsOf (JudgeLayers.field p "right")) with
    | .agreement k => .obj [("tag", .str "Success"), ("value", .obj [("outcome", .str "Agreement"), ("range", .int k),
        ("strength", .str "Comparable")])]
    | .differs i x y => .obj [("tag", .str "Success"), ("value", .obj [("outcome", .str "NonEquivalence"),
        ("index", .int i), ("left", JudgeMath.ratJ x), ("right", JudgeMath.ratJ y)])])
  | "prs_resolve" => some (ofJ (resolve (str p "how") (str p "independent_argument")))
  | "prs_substitute" => some (match recordOf? (sub p "record") with
    | some r => ofJ (substituteOnAgreement r)
    | none => reject "F-PRS-SUBSTITUTION" "record" "the record names its outcome and strength")
  | "prs_use" => some (match Strength.ofTag? (str p "strength"), useOf? (sub p "use") with
    | some st, some u => ofJ (use st (strs p "named") u)
    | _, _ => reject "F-PRS-LINK-OVERDRIVEN" "strength" "a link carries a strength of the ladder")
  | "prs_classify" => some (match classify (nonEqOf (sub p "record")) (boolOf p "claimed_non_equivalence") with
    | .ok (.witnessed l) => .obj [("tag", .str "Success"), ("value", .obj [("kind", .str "NonEquivalence"),
        ("level", .str l.tag)])]
    | .ok (.mismatch loc) => .obj [("tag", .str "Success"), ("value", .obj [("kind", .str "SignatureMismatch"),
        ("location", .str loc)])]
    | .error e => reject e.code e.field e.detail)
  | "prs_statement" => some (ofJ (checkStatement (nonEqOf (sub p "record"))))
  | "prs_claim" => some (ofJ (deriveClaim (str p "subject")))
  | "prs_failure" => some (ofJ (recordFailure (str p "family") (str p "scope")))
  | "prs_nonexistence" => some (ofJ (recordNonexistence (str p "evidence")))
  | _ => none

def judgments42 : List String :=
  ["prs_prism", "prs_compare", "prs_resolve", "prs_substitute", "prs_use", "prs_classify", "prs_statement", "prs_claim",
   "prs_failure", "prs_nonexistence"]

def route? (p : Json) (kernelHash : String) : Option Json :=
  match str p "judgment" with
  | "gmu_profile" => some (profile p)
  | "gmu_output" => some (output p)
  | "gmu_support" => some (support p)
  | "gmu_admit" => some (admit p)
  | "gmu_select" => some (select p)
  | "gmu_cross" => some (crossRoute p)
  | "gmu_negatives" => some (negatives p)
  | "gmu_successor" => some (successorRoute p)
  | "gmu_update" => some (update p)
  | "gmu_route" => some (routeCalls p)
  | "gmu_kernel_result" => some (kernelResult p kernelHash)
  | "gmu_campaign" => some (campaign p)
  | "gmu_reenter" => some (reenterRoute p)
  | _ => (((route39? p).orElse fun _ => route40? p).orElse fun _ => route41? p).orElse fun _ => route42? p

def judgments : List String :=
  ["gmu_profile", "gmu_output", "gmu_support", "gmu_admit", "gmu_select", "gmu_cross", "gmu_negatives",
   "gmu_successor", "gmu_update", "gmu_route", "gmu_kernel_result", "gmu_campaign", "gmu_reenter"] ++ judgments39 ++ judgments40 ++ judgments41 ++ judgments42

def routeAll (p : Json) (kernelHash : String) : Json := (route? p kernelHash).getD (JudgeRounds.routeAll p)

end GaiMua.JudgeUniverse
