import GaiMua.Engine.Server.Judge
import GaiMua.Engine.Server.JudgeTopos
import GaiMua.Core.Discover.Promote
import GaiMua.Core.Evolution.Inert
import GaiMua.Core.Evolution.Promotion

/-!
# The `judge` routes of the invention loop (M4-6): `prm_*` and `evo_*`

* `prm_claim`: the novelty levels the evidence keeps, and a published claim (`GaiMua.Discover.Promote.claim`).
* `prm_gate`: the promotion gate of an invented object (`gate`, `gate_sound`), returning the kept novelty vector.
* `prm_promote`, `prm_rollback`, `prm_head`, `prm_lineage`: the append-only registry (`promote`, `rollback`,
  `rollback_restores`, `lineage_acyclic`).
* `prm_order`, `prm_efficacy`, `prm_relevance`: the conjecture value order of §1.13 C4 (`order`, `sort_perm`).
* `prm_package`: a forged language package (`package`).
* `evo_target`, `evo_compose`, `evo_surface`: Problem 11 (`GaiMua.Inert`); `evo_campaign`: a recursive discovery
  campaign (`GaiMua.Promotion.campaign`, `[GM-EVO-197]`).
-/

namespace GaiMua.JudgePromote

open GaiMua.Judge GaiMua.JudgeTopos GaiMua.Discover.Promote GaiMua.Check GaiMua.Identity

def fld (p : Json) (k : String) : Json := (p.get? k).getD .null
def strsOf (j : Json) : List String := (arrOf j).filterMap fun | .str s => some s | _ => none
def natF (j : Json) (k : String) : Nat := ((j.getInt? k).getD 0).toNat

def ofJ {α : Type} (r : J α) (ok : α → Json) : Json :=
  match r with
  | .ok a => ok a
  | .error e => reject e.code e.field e.detail

def levelsOf? (j : Json) : Option (List Level) := (strsOf j).mapM Level.ofName?
def levelsJ (ls : List Level) : Json := .arr (ls.map fun l => .str l.name)

def evidenceOf (j : Json) : Evidence :=
  { valueKey := str j "value_key", equivalence := bool j "equivalence", term := str j "term",
    removedObstruction := str j "removed_obstruction", template := str j "template", worlds := natF j "worlds",
    preservation := str j "preservation_theorem", admission := bool j "admission", languageGap := str j "language_gap",
    acceptance := bool j "acceptance", structureKw := str j "structure_kw", model := bool j "model",
    raiseKind := str j "raise_kind", descentCompatible := bool j "descent_compatible", instances := natF j "instances",
    transport := str j "transport_theorem", newJudgment := bool j "new_judgment",
    soundness := str j "soundness_metatheorem", uses := natF j "uses" }

/-- A rational: an integer, or `{"num": n, "den": d}` with `d > 0` (canonical JSON carries integers only). -/
def ratOf? : Json → Option Rat
  | .int i => some i
  | j@(.obj _) => match j.getInt? "num", j.getInt? "den" with
    | some n, some d => if 0 < d then some ((n : Rat) / (d : Rat)) else none
    | _, _ => none
  | _ => none

open GaiMua.Reward in
def coordOf? (s : String) : Option Coord := canonical.find? (·.name == s)

open GaiMua.Reward in
def valueOf? (j : Json) : Option Value :=
  match j.get? "exact", j.get? "interval", j.getStr? "unknown", j.getStr? "inapplicable", j.getStr? "failure" with
  | some q, _, _, _, _ => (ratOf? q).map .exact
  | _, some (.arr [lo, hi]), _, _, _ => do pure (.interval (← ratOf? lo) (← ratOf? hi))
  | _, _, some r, _, _ => some (.unknown r)
  | _, _, _, some w, _ => some (.inapplicable w)
  | _, _, _, _, some f => some (.failure f)
  | _, _, _, _, _ => none

open GaiMua.Reward in
def recordOf? (j : Json) : Option (List (Coord × Value)) :=
  (arrOf j).mapM fun e => do pure (← coordOf? (str e "coord"), ← valueOf? (fld e "value"))

def requestOf? (j : Json) : Option Request := do
  pure ⟨str j "kind", str j "target", str j "obligation", bool j "admitted", natF j "worlds",
    ← levelsOf? (fld j "claimed"), ← levelsOf? (fld j "published"), ← recordOf? (fld j "reward"), str j "head",
    str j "predecessor"⟩

def eventOf? (j : Json) : Option Event :=
  match j.getStr? "promote", j.getStr? "rollback" with
  | some id, none => some (.promote id (strsOf (fld j "parents")) (str j "predecessor"))
  | none, some id => some (.rollback id (str j "to"))
  | _, _ => none

def eventJ : Event → Json
  | .promote id ps p => .obj [("promote", .str id), ("parents", .arr (ps.map .str)), ("predecessor", .str p)]
  | .rollback id to => .obj [("rollback", .str id), ("to", .str to)]

def logOf? (j : Json) : Option (List Event) := (arrOf j).mapM eventOf?

def logJ (log : List Event) : Json := .obj [("log", .arr (log.map eventJ)), ("head", .str (head log))]

def keyOf (j : Json) : String × Key :=
  (str j "id", ⟨bool j "survived", natF j "efficacy", natF j "relevance", natF j "unity", natF j "depth",
    natF j "novelty", natF j "length"⟩)

def implsOf (j : Json) : List (String × String) := (arrOf j).map fun e => (str e "implication", str e "outcome")

partial def compOf? (j : Json) : Option GaiMua.Inert.Comp :=
  let two (k : String) (mk : GaiMua.Inert.Comp → GaiMua.Inert.Comp → GaiMua.Inert.Comp) : Option GaiMua.Inert.Comp :=
    match j.get? k with
    | some (.arr [a, b]) => do pure (mk (← compOf? a) (← compOf? b))
    | _ => none
  match j.getStr? "call" with
  | some m => some (.call m)
  | none => (two "seq" .seq).orElse fun _ => (two "par" .par).orElse fun _ => (two "feed" .feed).orElse fun _ =>
      match j.get? "iter" with
      | some it => do pure (.iter (natF it "n") (← compOf? (fld it "body")))
      | none => none

def capOf? (s : String) : Option GaiMua.Inert.Cap :=
  [GaiMua.Inert.Cap.capture, .validate, .sandbox, .retrieve, .compatibility, .assemble, .report, .sign, .certify,
   .promote, .activate, .pointer, .selectPredecessor, .rollback].find? fun c => (reprStr c).endsWith s

def malformed (field : String) : Json := reject "F-TGD-PROMOTION-UNGATED" field "the request does not parse"

def route? (p : Json) : Option Json :=
  match str p "judgment" with
  | "prm_claim" => some (match levelsOf? (fld p "claimed"), levelsOf? (fld p "published") with
      | some c, some pub => ofJ (claim (evidenceOf (fld p "evidence")) c pub (str p "external")) fun k =>
          value (.obj [("kept", levelsJ k), ("top", match top k with | some l => .str l.name | none => .null),
            ("reading", .str "internal levels only; external novelty is status Q")])
      | _, _ => malformed "levels")
  | "prm_gate" => some (match requestOf? (fld p "request"), (strsOf (fld p "required")).mapM coordOf?,
        (arrOf (fld p "competitors")).mapM recordOf? with
      | some r, some rq, some cs => ofJ (gate (strsOf (fld p "trusted")) rq (evidenceOf (fld p "evidence")) cs r) fun k =>
          value (.obj [("class", .str "promotion-admitted"), ("novelty", levelsJ k),
            ("top", match top k with | some l => .str l.name | none => .null),
            ("decided_by", .str "GaiMua.Discover.Promote.gate_sound (ring R1)"),
            ("reading", .str "the registry is an untrusted module: promotion changes candidates, never a status")])
      | _, _, _ => malformed "request")
  | "prm_promote" => some (match logOf? (fld p "log") with
      | some log => ofJ (promote log (str p "entry_id") (strs p "parents") (str p "predecessor")) fun l => value (logJ l)
      | none => malformed "log")
  | "prm_rollback" => some (match logOf? (fld p "log") with
      | some log => ofJ (rollback log (str p "entry_id")) fun l => value (logJ l)
      | none => malformed "log")
  | "prm_head" => some (match logOf? (fld p "log") with
      | some log => value (.obj [("head", .str (head log)), ("ids", .arr ((ids log).map .str))])
      | none => malformed "log")
  | "prm_lineage" => some (match logOf? (fld p "log") with
      | some log => ofJ (lineage log) fun _ => value (.obj [("class", .str "lineage-acyclic"),
          ("decided_by", .str "GaiMua.Discover.Promote.lineage_acyclic (ring R1)")])
      | none => malformed "log")
  | "prm_order" => some (ofJ (order (str p "reading") (implsOf (fld p "counted")) ((arrOf (fld p "keys")).map keyOf))
      fun (ks : List (String × Key)) => value (.obj [("order", .arr (ks.map fun k => .str k.1)),
        ("reading", .str "investigation order only; changes no status or proof field")]))
  | "prm_efficacy" => some (value (.obj [("efficacy", .int (efficacy (implsOf (fld p "implications"))))]))
  | "prm_relevance" => some (value (.obj [("relevance", .int (relevance (pairsOf' (fld p "edges"))
      ((arrOf (fld p "weights")).map fun w => (str w "id", natF w "weight")) (str p "conjecture")))]))
  | "prm_package" => some (ofJ (package (bool p "definition") (bool p "notation") (bool p "documentation")
      (str p "fidelity_seal") (str p "receipt_seal") (bool p "meaning_from_name")) fun _ =>
        value (.obj [("class", .str "package-complete")]))
  | "evo_target" => some (ofJ (GaiMua.Inert.target (str p "target") (strs p "trusted")) fun _ => success)
  | "evo_compose" => some (match compOf? (fld p "composition") with
      | some c => ofJ (GaiMua.Inert.compose c) fun _ => value (.obj [("class", .str "inert-composition"),
          ("decided_by", .str "GaiMua.Inert.problem_11 (ring R1)")])
      | none => reject "F-EVC-CAPABILITY-DENIED" "composition" "a composition of calls, seq, par, feed and iter")
  | "evo_surface" => some (match (arrOf (fld p "methods")).mapM (fun m => do
        pure (⟨str m "name", ← capOf? (str m "effect")⟩ : GaiMua.Inert.Method)) with
      | some ms => ofJ (GaiMua.Inert.surface ms) fun _ => success
      | none => reject "F-EVC-CAPABILITY-DENIED" "methods" "every method names one of the fourteen effects")
  | "evo_campaign" => some (ofJ (GaiMua.Promotion.campaign (strs p "catalogue") (strs p "used") (nat p "depth")
      (nat p "bound") (bool p "immutable") (bool p "self_certified") (bool p "authority_from_depth") (strs p "terminal"))
      fun _ => success)
  | _ => none
where
  pairsOf' (j : Json) : List (String × String) := (arrOf j).map fun e => (str e "from", str e "to")

def judgments : List String :=
  ["prm_claim", "prm_gate", "prm_promote", "prm_rollback", "prm_head", "prm_lineage", "prm_order", "prm_efficacy",
   "prm_relevance", "prm_package", "evo_target", "evo_compose", "evo_surface", "evo_campaign"]

end GaiMua.JudgePromote
