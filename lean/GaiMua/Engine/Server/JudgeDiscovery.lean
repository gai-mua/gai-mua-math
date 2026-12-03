import GaiMua.Engine.Server.Judge
import GaiMua.Engine.ModP
import GaiMua.Core.Math.Galois
import GaiMua.Core.Math.Site
import GaiMua.Core.Math.Descent
import GaiMua.Core.Discovery.RisingSea
import GaiMua.Core.Gdra.Model

/-!
# The `judge` method for Chapters 14, 60 and 74: finite fields, étale algebras, actions, rising-sea events
-/

namespace GaiMua.JudgeDiscovery

open GaiMua.Judge

def natJ (n : Nat) : Json := .int n
def natsJ (l : List Nat) : Json := .arr (l.map natJ)
def arrOf (j : Json) : List Json := match j with | .arr xs => xs | _ => []
def natList (j : Json) : List Nat := Site.natList j
def natMat (j : Json) : List (List Nat) := (arrOf j).map natList
def ofR {α : Type} (field : String) (r : Finite.R α) (f : α → Json) : Json :=
  match r with
  | .ok a => f a
  | .error (c, d) => reject c field d

/-! ## Chapter 14 -/

def noRoot (p : Json) : Json :=
  let q := nat p "p"
  let d := nat p "d"
  if q < 3 || q > 100000 then reject "F-ETL-DEGREE-EXCEEDED" "p" "unsupported: the exhaustive fragment admits odd p up to 100000"
  else value (.obj [("p", natJ q), ("d", natJ d), ("no_root", .bool (Galois.noRoot q d)),
    ("method", .str "exhaustion over the residues 0..p-1")])

def fp2J (x : Galois.Fp2) : Json := natsJ [x.a, x.b]

def extension (p : Json) : Json :=
  let q := nat p "p"
  let d := nat p "d"
  if q < 3 || q > 100000 then reject "F-ETL-DEGREE-EXCEEDED" "p" "unsupported: the fragment admits odd p up to 100000"
  else if !Galois.noRoot q d then
    reject "F-ETL-FIBRE-UNVERIFIED" "d" "d is a square modulo p: x^2 - d splits over F_p and the extension is not a field"
  else
    let cs := Galois.extensionChecks q d
    value (.obj [("field", .str s!"F_{q}[t]/(t^2 - {d})"), ("degree", natJ 2),
      ("checks", .obj (cs.map fun (n, b) => (n, .bool b))),
      ("frobenius_t", fp2J (Galois.frob q d ⟨0, 1⟩)),
      ("fixed_basis", .arr [.str "1"]),
      ("descent", .str "Frobenius acts on the basis {1, t} as 1 ↦ 1, t ↦ −t; with its additivity in characteristic p (cited), its fixed points are the image of F_p")])

def algebraOf (j : Json) : Galois.Algebra :=
  ⟨nat j "p", nat j "dimension", (arrOf ((j.get? "structure_constants").getD .null)).map natMat,
   natList ((j.get? "unit").getD .null)⟩

def etale (p : Json) : Json :=
  if bool p "finite_dimension_only" then
    reject "F-ETC-FINITE-AS-ETALE" "ground" "finite dimension alone does not imply étale; the trace test decides"
  else
    let A := algebraOf (sub p "algebra")
    let inv := (Engine.ModP.inverse A.p A.n A.tracePairing).getD []
    ofR "algebra" (Galois.checkEtale A inv) fun _ =>
      value (.obj [("kind", .str "EtalenessCertificate"), ("trace_pairing", .arr (A.tracePairing.map natsJ)),
        ("inverse", .arr (inv.map natsJ)), ("profile", .str "commutative unital F_p structure constants")])

def actionOf (j : Json) : Galois.Action :=
  ⟨nat j "points", natMat ((j.get? "permutations").getD .null), natMat ((j.get? "table").getD .null), nat j "identity"⟩

def action (p : Json) : Json :=
  let G := actionOf (sub p "action")
  if (p.getStr? "claim").any (["GaloisCategory", "FibreFunctor", "FundamentalGroup"].contains ·) then
    reject "F-ETC-FRAGMENT-AS-CATEGORY" "claim"
      "a presented action fragment is not a Galois category, a geometric fibre functor or the full fundamental group"
  else ofR "action" (Galois.checkAction G) fun _ =>
    value (.obj [("kind", .str "PresentedFiniteAction"), ("order", natJ G.size),
      ("orbits", .arr ((G.pts.map G.orbit).eraseDups.map natsJ)),
      ("stabilisers", .arr (G.pts.map fun x => .obj [("point", natJ x), ("elements", natsJ (G.stabiliser x))])),
      ("galois_category_certified", .bool false)])

def actionQuotient (p : Json) : Json :=
  let G := actionOf (sub p "action")
  if (p.getStr? "name").any (["ProfiniteGroup", "EtaleFundamentalGroup", "ReconstructionWitness"].contains ·) then
    reject "F-ETC-FINITE-AS-PROFINITE" "name"
      "a finite quotient presentation is not a profinite group, an étale fundamental-group quotient or a reconstruction witness"
  else ofR "action" (Galois.checkAction G) fun _ =>
    let cls := Galois.quotientClasses G
    value (.obj [("kind", .str "FiniteQuotientPresentation"), ("kernel", natsJ G.kernel),
      ("order", natJ cls.length), ("classes", .arr (cls.map natsJ)), ("pi1_origin", .str "unestablished")])

/-! ## Chapter 74 -/

def stepOf (j : Json) : RisingSea.Step :=
  ⟨(j.getStr? "predecessor_state_digest").getD "", (j.getStr? "step_kind").getD "",
   RisingSea.strs j "obligations_opened",
   ((j.getArr? "obligations_discharged").getD []).filterMap (fun e => do
      pure ((← e.getStr? "id"), (← e.getStr? "by"))),
   RisingSea.strs j "obligations_carried", RisingSea.strs j "obligations_terminal",
   nat j "budget_debit", (j.getStr? "authority_effect").getD "", (j.getStr? "successor_state_digest").getD ""⟩

def stateOf (j : Json) : RisingSea.State :=
  ⟨(j.getStr? "digest").getD "", RisingSea.strs j "open", nat j "spent", bool j "stopped"⟩

def stateJ (s : RisingSea.State) : Json :=
  .obj [("digest", .str s.digest), ("open", .arr (s.openObs.map .str)), ("spent", natJ s.spent),
    ("stopped", .bool s.stopped)]

def rsFreeze (p : Json) : Json :=
  let m := sub p "manifest"
  ofR "manifest" (RisingSea.freezeSemantic m) fun s =>
    let m' := match m with
      | .obj kvs => Json.obj (kvs.filter (·.1 != "semantic_manifest_digest") ++ [("semantic_manifest_digest", .str s)])
      | other => other
    value (.obj [("semantic_manifest_digest", .str s), ("manifest_record_digest", .str (RisingSea.recordDigest m'))])

def rsAdvance (p : Json) : Json :=
  ofR "manifest" (RisingSea.checkFrozen (sub p "manifest")) fun _ =>
    ofR "step" (RisingSea.advance (stateOf (sub p "state")) (stepOf (sub p "step"))) fun s => value (stateJ s)

def pairsNat (j : Json) : List (String × Nat) :=
  (arrOf j).filterMap fun e => match e with
    | .arr [.str a, .int n] => some (a, n.toNat)
    | _ => none

def rsShortcuts (p : Json) : Json :=
  let m := sub p "manifest"
  let s := sub p "successor"
  let succ : RisingSea.Successor := ⟨RisingSea.strs s "expressible", pairsNat ((s.get? "invariants").getD .null),
    (s.getStr? "equality").getD "",
    (arrOf ((s.get? "primitives").getD .null)).filterMap fun e => do
      pure ((← e.getStr? "name"), (e.getStr? "anchor").getD "", (e.getStr? "replaces").getD "")⟩
  ofR "successor" (RisingSea.checkShortcuts (RisingSea.strs m "frozen_predicates")
      (pairsNat ((m.get? "protected_invariants").getD .null)) (RisingSea.strs m "equality_order")
      ((m.getStr? "equality_profile").getD "") succ) fun _ =>
    value (.obj [("deleted_predicate", .bool false), ("forgotten_invariant", .bool false),
      ("weakened_equality", .bool false), ("renamed_unknown", .bool false)])

def rsProgress (p : Json) : Json :=
  -- each component declares its direction; a component where lower is better is compared negated
  let cs := (arrOf ((p.get? "components").getD .null)).filterMap fun e => do
    let s : Rat := if e.getStr? "better" == some "lower" then -1 else 1
    pure ((← e.getStr? "name"), s * (← (e.get? "before").bind Descent.ratOf), s * (← (e.get? "after").bind Descent.ratOf))
  ofR "components" (RisingSea.assessProgress (strs p "declared") cs (bool p "aggregate")) fun r => value (.str r.name)

def rsFixedPoint (p : Json) : Json :=
  ofR "fixed_point" (RisingSea.checkFixedPoint (strs p "met") (nat p "rechecks") (bool p "shared_assumption")
    (strs p "exiled")) fun _ => success

def rsClose (p : Json) : Json :=
  let f := sub p "facts"
  let req := RisingSea.applicableGrounds (bool f "objective_discharged") (bool f "fixed_point_accepted")
    (bool f "residuals") (bool f "drift") (bool f "budget_exhausted") (bool f "failed")
  let c := sub p "closure"
  ofR "closure" (RisingSea.checkClosure req (RisingSea.strs c "terminal_grounds")
    ((c.get? "difficulty_verdict").getD .null) (bool p "activate")) fun _ =>
    value (.obj [("required_grounds", .arr (req.map .str))])

def rsImport (p : Json) : Json :=
  let imports := (arrOf ((p.get? "import_map").getD .null)).filterMap fun e => do
    pure ((← e.getStr? "item"), (← e.getStr? "disposition"))
  ofR "import_map" (RisingSea.checkImport (strs p "material") imports (nat p "predecessor_spent") (nat p "inherited_spent"))
    fun _ => success


/-! ## Chapter 53 / Problem 9: GDRA campaigns -/

def effectOf (s : String) : Option Gdra.Effect :=
  [("none", Gdra.Effect.none), ("proof_issue", .proofIssue), ("status_elevation", .statusElevation),
   ("activation", .activation), ("publication", .publication), ("release", .release)].lookup s

def fclassOf (s : String) : Option Gdra.FClass :=
  [("binding", Gdra.FClass.binding), ("authority", .authority), ("execution", .execution), ("descent", .descent),
   ("evidence", .evidence), ("governance", .governance)].lookup s

def dispOf (j : Json) : Option Gdra.Disp :=
  match j.getStr? "kind" with
  | some "NotRequested" => some .notRequested
  | some "Pending" => some .pending
  | some "Satisfied" => some (.satisfied (nat j "receipt"))
  | some "Partial" => some (.partialResult (nat j "receipt") (nat j "residue"))
  | some "Failed" => ((j.getStr? "class").bind fclassOf).map (.failed · (nat j "predicate"))
  | some "Unsupported" => some (.unsupported (nat j "fragment"))
  | some "Exhausted" => some (.exhausted (nat j "bound") (nat j "open_region"))
  | some "Stale" => some (.stale (nat j "cause"))
  | some "Quarantined" => some (.quarantined (nat j "reason"))
  | _ => none

def dispName : Gdra.Disp → String
  | .notRequested => "NotRequested" | .pending => "Pending" | .satisfied _ => "Satisfied"
  | .partialResult _ _ => "Partial" | .failed _ _ => "Failed" | .unsupported _ => "Unsupported"
  | .exhausted _ _ => "Exhausted" | .stale _ => "Stale" | .quarantined _ => "Quarantined"

def eventOf (j : Json) : Option Gdra.Event := do
  pure ⟨nat j "key", nat j "pred", nat j "succ", nat j "coord", ← (j.get? "disp").bind dispOf,
    ← effectOf ((j.getStr? "effect").getD "none"), bool j "imported", natList ((j.get? "debit").getD .null),
    natList ((j.get? "counter").getD .null), bool j "closure"⟩

def ruleOf (s : String) : Option Gdra.Rule :=
  if s == "additive" then some .additive else if s == "peak" then some .peak else none

def gdraRun (p : Json) : Json :=
  let c := sub p "config"
  let rules := (strs c "rules").filterMap ruleOf
  if rules.length != (strs c "rules").length then reject "F-GDR-WEIGHTED-DISPOSITION" "config" "a budget rule is additive or peak"
  else
  let cfg : Gdra.Config := ⟨nat c "init", rules, natList ((c.get? "limits").getD .null), nat c "external_proof_coord",
    natList ((c.get? "mandatory").getD .null)⟩
  let raw := arrOf ((p.get? "events").getD .null)
  let evs := raw.filterMap eventOf
  if evs.length != raw.length then reject "F-GDR-CLASS-COLLAPSED" "events" "an event outside the closed vocabulary"
  else
  let s := Gdra.run cfg evs
  value (.obj [("head", natJ s.head), ("accepted", natsJ (s.history.map (·.key))),
    ("coords", .arr (s.coords.map fun (k, d) => .obj [("coord", natJ k), ("disp", .str (dispName d))])),
    ("used", natsJ s.used), ("counter", natsJ s.counter),
    ("quarantined", natsJ (s.quarantine.map (·.1))), ("incidents", natsJ (s.incidents.map (·.key))),
    ("closed", .bool s.closed), ("ready", .bool (Gdra.ready cfg s)),
    ("canonical", .arr (evs.map fun e => natsJ e.enc))])

def route? (p : Json) : Option Json :=
  match str p "judgment" with
  | "fp_no_root" => some (noRoot p)
  | "quadratic_extension" => some (extension p)
  | "etale" => some (etale p)
  | "action" => some (action p)
  | "action_quotient" => some (actionQuotient p)
  | "rs_freeze" => some (rsFreeze p)
  | "rs_advance" => some (rsAdvance p)
  | "rs_shortcuts" => some (rsShortcuts p)
  | "rs_progress" => some (rsProgress p)
  | "rs_fixed_point" => some (rsFixedPoint p)
  | "rs_close" => some (rsClose p)
  | "rs_import" => some (rsImport p)
  | "gdra_run" => some (gdraRun p)
  | _ => none

def judgments : List String := ["fp_no_root", "quadratic_extension", "etale", "action", "action_quotient",
  "rs_freeze", "rs_advance", "rs_shortcuts", "rs_progress", "rs_fixed_point", "rs_close", "rs_import", "gdra_run"]

end GaiMua.JudgeDiscovery
