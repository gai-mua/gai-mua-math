import GaiMua.Engine.Server.JudgeRunner
import GaiMua.Core.Contracts.Review
import GaiMua.Core.Kernel.Tower
import GaiMua.Core.Kernel.Readouts
import GaiMua.Core.Licence.Report
import GaiMua.Core.Math.Distinctions

/-!
# The `judge` method for the review items built in M3

* `rv_*` — Part VII (`GaiMua.Contracts.Review`): resolution, the Foundation IR, the failure algebra, benchmarks, the
  étale and Galois contracts, links, the literal theory, gluing, countermodels, grounding.
* `tw_*` — Chapter 28 (`GaiMua.Kernel.Tower`); `ro_*` — Chapters 29–33 (`GaiMua.Kernel.Readouts`).
* `lr_*` — Chapter 37 (`GaiMua.Licence.Report`); `ds_*` — Part II (`GaiMua.Distinctions`).
-/

namespace GaiMua.JudgeReview

open GaiMua.Judge GaiMua.JudgeContracts GaiMua.JudgeUniverse GaiMua.JudgeTre

def arr (j : Json) : List Json := match j with | .arr xs => xs | _ => []
def natL (j : Json) : List Nat := (arr j).filterMap fun x => match x with | .int i => some i.toNat | _ => none
def intL (j : Json) : List Int := (arr j).filterMap fun x => match x with | .int i => some i | _ => none
def field (p : Json) (k : String) : Json := (p.get? k).getD .null

def ofJs {α : Type} (r : Identity.J α) (f : α → Json) : Json :=
  match r with
  | .ok a => f a
  | .error e => reject e.code e.field e.detail

/-! ## Part VII -/

open Contracts.Review in
def lineageOf (j : Json) : Option Lineage :=
  match str j "kind" with
  | "closure" => some (.closure (strs j "refs"))
  | "not_applicable" => some .notApplicable
  | "unknown" => some .unknown
  | _ => none

open Contracts.Review in
def lineageJ : Lineage → Json
  | .closure rs => .obj [("kind", .str "closure"), ("refs", .arr (rs.map .str))]
  | .notApplicable => .obj [("kind", .str "not_applicable")]
  | .unknown => .obj [("kind", .str "unknown")]

open Contracts.Review in
def routeAlg? (p : Json) : Option Json :=
  match str p "judgment" with
  | "rv_resolve" => some (
      let reg : Registry := (arr (field p "registry")).filterMap fun e => (lineageOf (field e "lineage")).map
        fun l => ((str e "epoch", str e "label"), l)
      ofJs (resolve reg (str p "epoch") (str p "label") (boolOf p "across_epochs") (p.getStr? "report_as")) fun l =>
        value (.obj [("lineage", lineageJ l)]))
  | "rv_ir" => some (let ir := field p "ir"
      ofJ (checkIR ⟨strs ir "layers", str ir "source_scope", str ir "declarations_scope", strs ir "source_obligations",
        strs ir "obligations"⟩ (str p "reported_as")))
  | "rv_refute" => some (match Failure.ofTag? (str p "failure") (boolOf p "witness_checked") with
    | some f => ofJ (refute ⟨f, "none", false⟩ (str p "via"))
    | none => reject "F-KFC-FAILURE-AS-REFUTATION" "failure" "not a constructor of the closed failure algebra")
  | "rv_benchmark" => some (ofJ (compareScores (pairsOf (field p "old") "field" "value") (pairsOf (field p "new") "field" "value")
      (boolOf p "amendment")))
  | "rv_name" => some (ofJs (nameOutput (str p "contract") (str p "name")) fun s => value (.obj [("success_type", .str s)]))
  | "rv_surjective" => some (ofJ (certifySurjectivity (natOf p "target") ((arr (field p "family")).map natL) (str p "basis")))
  | "rv_summary" => some (ofJs (summary ((arr (field p "obligations")).map fun o => (str o "text", o.getStr? "authority"))
      (str p "read_as")) fun os => value (.obj [("obligations", .arr (os.map .str))]))
  | "rv_link" => some (ofJs (link (boolOf p "allowed") (str p "evidence") (str p "reported_as")) fun r =>
      value (.obj [("result", .str r)]))
  | "rv_literal" => some (ofJs (literalTheory (strs p "obligations") (p.getStr? "derive")) fun (os, rec) =>
      value (.obj [("obligations", .arr (os.map .str)), ("non_promotion_record", .str rec)]))
  | "rv_glue" => some (ofJs (glue (p.getStr? "overlap_contract") (p.getStr? "effectivity") (str p "method")) fun r =>
      value (.obj [("result", .str r)]))
  | "rv_countermodel" => some (
      let claimOf (j : Json) : Claim := ⟨str j "kind", strs j "premises", str j "conclusion"⟩
      ofJs (countermodel (claimOf (field p "claim")) ((p.get? "countermodel").map claimOf) (str p "read_as")) fun r =>
        value (.obj [("result", .str r)]))
  | "rv_ground" => some (ofJs (ground (strs p "symbols") (pairsOf (field p "interpretation") "symbol" "denotation")) fun u =>
      value (.obj [("unresolved", .arr (u.map .str))]))
  | _ => none

/-! ## The kernel tower and its read-outs -/

open Kernel.Tower in
def structureOf (j : Json) : Structure :=
  ⟨str j "site", (arr (field j "cover")).map natL, (arr (field j "nerve")).filterMap (fun x => match x with
    | .arr [.int a, .int b] => some (a.toNat, b.toNat) | _ => none), str j "restrictions", str j "coefficients"⟩

open Kernel.Tower in
def channelOf? : String → Option Channel
  | "index" => some .index | "section" => some .section_ | "certificate" => some .certificate | _ => none

open Kernel.Tower Kernel.Readouts in
def routeKernel? (p : Json) : Option Json :=
  match str p "judgment" with
  | "tw_order" => some (ofJ (checkOrder (strs p "order")))
  | "tw_degenerate" => some (ofJs (degenerate (str p "scope")) fun ms => value (.obj [("modules", .arr (ms.map .str))]))
  | "tw_query" => some (
      let store := (arr (field p "results")).foldl (fun s r => Store.insert s
        (Result.mk (structureOf (field r "structure")) (intL (field r "values")) (str r "verdict"))) ([] : Store)
      ofJs (queryByValues store (intL (field p "values"))) fun r => value (.obj [("verdict", .str r.verdict),
        ("stored", .int store.length)]))
  | "tw_run" => some (match (arr (field p "routes")).mapM (fun r => (channelOf? (str r "channel")).map (·, str r "to")) with
    | some rs => ofJ (checkRun rs (strs p "disabled"))
    | none => unknownInput "channel")
  | "tw_checks" => some (value (.obj [("checks", .arr (layers.map fun l => .obj [("layer", .str l),
      ("check", .str ((callChecks (str p "caller") l).getD ""))]))]))
  | "ro_sufficiency" => some (ofJs (querySufficiency ((arr (field p "cached_for")).map natL) (boolOf p "cached")
      ((arr (field p "cover")).map natL) (natL (field p "region")) (boolOf p "use_cache")) fun b =>
      value (.obj [("sufficient", .bool b)]))
  | "ro_cache" => some (
      let cache := (arr (field p "records")).foldl (fun c r => CoverCache.put c
        (CoverRecord.mk (str r "transition") ((arr (field r "cover")).map natL) [] (intL (field r "buffer")))) ([] : CoverCache)
      ofJs (cacheKey (str p "key")) fun () => value (.obj [("entries", .int cache.length)]))
  | "ro_levels" => some (
      let lv (j : Json) : Level := ⟨(arr (field j "tilted")).filterMap (fun x => match x with
        | .arr [.int a, .int b] => some (a.toNat, b.toNat) | _ => none), intL (field j "buffer")⟩
      ofJs (identifyLevels (lv (field p "left")) (lv (field p "right")) (str p "basis")) fun b =>
        value (.obj [("same_level", .bool b)]))
  | "ro_ledger" => some (
      let certOf (j : Json) : Cert := if str j "ledger" == "norm" then .norm (natOf j "bound") (natOf j "amplification")
        else .annihilator (natOf j "order")
      ofJs (compose (str p "law") (certOf (field p "left")) (certOf (field p "right"))) fun c =>
        value (.obj [("ledger", .str c.ledger)]))
  | "ro_instrument" => some (ofJs (readInstrument (str p "kind") (str p "verdict")) fun g =>
      value (.obj [("grade", .str (match g with | .local_ => "local_measurement" | .global => "global"))]))
  | "ro_rank" => some (ofJs (rank ((arr (field p "propositions")).map fun q => ⟨str q "name", natL (field q "sieve")⟩)
      (str p "by")) fun n => value (.obj [("incomparable_pairs", .int n)]))
  | "ro_load" => some (ofJs (load (strs p "declared") ((arr (field p "entries")).map fun e =>
      ⟨str e "id", boolOf e "parsed", strs e "connectives", strs e "atoms"⟩)) fun ids => value (.obj [("loaded", .arr (ids.map .str))]))
  | "ro_conformal" => some (ofJs (conformal (natL (field p "scores")) (natOf p "alpha_num") (natOf p "alpha_den")) fun (t, lvl, dir) =>
      value (.obj [("threshold", match t with | .value v => .int v | .sentinel => .str "sentinel"), ("level", .str lvl),
        ("direction", .str dir)]))
  | _ => none

/-! ## Licence reports and Part II distinctions -/

open Licence.Report in
def routeLicence? (p : Json) : Option Json :=
  match str p "judgment" with
  | "lr_split" => some (ofJs (split ((arr (field p "parts")).map fun q => ⟨str q "text", str q "kind", str q "grade"⟩)
      (p.getStr? "one_grade")) fun ps => value (.obj [("parts", .int ps.length)]))
  | "lr_licence" => some (match (strs p "support").mapM statusOf? with
    | some ss => ofJs (licenceAt ss (str p "rule")) fun s => value (.obj [("grade", .str (toString (repr s)))])
    | none => unknownInput "status")
  | "lr_unit" => some (ofJ (passUnit (str p "kind") (str p "evidence")))
  | "lr_emit" => some (
      let reg := (arr (field p "register")).map fun r => (⟨str r "sentence", strs r "support", str r "ceiling", str r "cap",
        r.getStr? "rider"⟩ : Registered)
      ofJs (emit reg (str p "sentence")) fun r => ofJ (riderIn r (str p "printed")))
  | "lr_consume" => some (let n := field p "statement"
      ofJ (consume ⟨str n "number", str n "status", str n "grade", strs n "hypotheses", str n "locator"⟩ (str p "cited_grade")
        (strs p "available")))
  | "lr_screen" => some (ofJ (screen (str p "subject") (str p "asserted")))
  | _ => none

open Distinctions in
def routeMath? (p : Json) : Option Json :=
  match str p "judgment" with
  | "ds_identify" => some (
      let alg (j : Json) : Galois.Algebra := ⟨natOf j "p", natOf j "n", (arr (field j "mult")).map fun r => (arr r).map natL,
        natL (field j "unit")⟩
      ofR "identify" (identifySchemes ⟨alg (field p "left"), str p "universe"⟩ ⟨alg (field p "right"), str p "universe"⟩
        (str p "basis") ((arr (field p "forward")).map natL) ((arr (field p "backward")).map natL)) fun () => success)
  | "ds_morphism" => some (ofJ (recordMorphism (str p "relation") (str p "recorded_as")))
  | "ds_triangle" => some (ofJ (recordTriangle (str p "witness") (str p "cone_choice") (boolOf p "compose_functorially")))
  | "ds_evaluate" => some (ofJs (evaluate ⟨str p "operation", str p "input_class", strs p "fragment"⟩ (str p "input") (str p "value"))
      fun r => value (match r with
        | .value v => .obj [("value", .str v)]
        | .obligations os => .obj [("obligations", .arr (os.map .str))]))
  | "ds_comparison" => some (ofJs (claimComparison (boolOf p "requested_value")) fun os => value (.obj [("obligations", .arr (os.map .str))]))
  | "ds_transport" => some (ofJ (transportProperty (strs p "refers_to") (str p "variance")))
  | "ds_intersection" => some (ofJ (recordIntersection (str p "kind") (str p "recorded_as")))
  | "ds_stability" => some (ofJ (stability (str p "property") (str p "stability_of") (strs p "hypotheses")))
  | "ds_base_change" => some (ofJ (baseChange (strs p "preserved") (strs p "introduced") (strs p "claimed_preserved")))
  | "ds_derive" => some (match IdentityKind.ofTag? (str p "from"), IdentityKind.ofTag? (str p "to") with
    | some a, some b => ofJ (derive a b)
    | _, _ => unknownInput "identity kind")
  | "ds_reflexivity" => some (ofJ (inferReflexivity (str p "basis") (str p "claim")))
  | "ds_ledger" => some (
      let est : Coefficient := if str p "established" == "band" then .band (str p "name") else .structureGroup (str p "name")
      ofJs (ledgerCoefficient est (p.getStr? "force_group")) fun c => value (.obj [("coefficient", .str (match c with
        | .band b => s!"band {b}" | .structureGroup g => s!"structure group {g}"))]))
  | _ => none

def judgments : List String :=
  ["rv_resolve", "rv_ir", "rv_refute", "rv_benchmark", "rv_name", "rv_surjective", "rv_summary", "rv_link", "rv_literal",
   "rv_glue", "rv_countermodel", "rv_ground", "tw_order", "tw_degenerate", "tw_query", "tw_run", "tw_checks",
   "ro_sufficiency", "ro_cache", "ro_levels", "ro_ledger", "ro_instrument", "ro_rank", "ro_load", "ro_conformal",
   "lr_split", "lr_licence", "lr_unit", "lr_emit", "lr_consume", "lr_screen", "ds_identify", "ds_morphism",
   "ds_triangle", "ds_evaluate", "ds_comparison", "ds_transport", "ds_intersection", "ds_stability", "ds_base_change",
   "ds_derive", "ds_reflexivity", "ds_ledger"]

def routeAll (p : Json) (kernelHash : String) (authorities : List String) : Json :=
  ((((routeAlg? p).orElse fun _ => routeKernel? p).orElse fun _ => routeLicence? p).orElse fun _ => routeMath? p).getD
    (JudgeRunner.routeAll p kernelHash authorities)

end GaiMua.JudgeReview
