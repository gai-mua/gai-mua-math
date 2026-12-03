import GaiMua.Engine.Server.Judge
import GaiMua.Core.Kernel.Context
import GaiMua.Core.Kernel.Logic
import GaiMua.Core.Kernel.Nucleus
import GaiMua.Core.Kernel.Holonomy
import GaiMua.Engine.PingPong
import GaiMua.Core.Math.Scheme
import GaiMua.Core.Math.Homological
import GaiMua.Core.Math.SixFunctor
import GaiMua.Core.Math.Motive
import GaiMua.Core.Math.Proxy

/-!
# The `judge` method for the layers L0, L3, L6, L7–L8 and Chapters 11, 15–18

Each route reads its inputs and calls a judgment of `GaiMua.Core`.
-/

namespace GaiMua.JudgeLayers

open GaiMua.Judge

def natJ (n : Nat) : Json := .int n
def natsJ (l : List Nat) : Json := .arr (l.map natJ)
def arrOf (j : Json) : List Json := match j with | .arr xs => xs | _ => []
def objOf (j : Json) : List (String × Json) := match j with | .obj kvs => kvs | _ => []
def natList (j : Json) : List Nat := Site.natList j
def natMat (j : Json) : List (List Nat) := (arrOf j).map natList
def ratJ (q : Rat) : Json := Descent.ratJ q
def vecOf (j : Json) : LinAlg.Vec := (arrOf j).filterMap Descent.ratOf
def matOf (j : Json) : LinAlg.Mat := (arrOf j).map vecOf
def vecJ (v : LinAlg.Vec) : Json := .arr (v.map ratJ)
def matJ (m : LinAlg.Mat) : Json := .arr (m.map vecJ)
def field (p : Json) (k : String) : Json := (p.get? k).getD .null
def ofR {α : Type} (fld : String) (r : Finite.R α) (f : α → Json) : Json :=
  match r with
  | .ok a => f a
  | .error (c, d) => reject c fld d
def pairs (j : Json) : List (Nat × Nat) := (arrOf j).filterMap Site.pairOf
def strsOf (j : Json) : List String := (arrOf j).filterMap fun | .str s => some s | _ => none

/-! ## L0 -/

def latticeOf (s : String) : Context.Lattice := if s == "linear-subspaces" then .linearSubspaces else .downSets

def contextSite (p : Json) : Json :=
  ofR "atoms" (Context.buildSite (nat p "atoms") (pairs (field p "relation")) (latticeOf (str p "lattice"))) fun (P, S) =>
    value (.obj [("order", .arr (P.le.map fun (a, b) => natsJ [a, b])), ("classes", natsJ P.objects),
      ("contexts", .arr ((Context.downSets P).map natsJ)), ("objects", natJ S.poset.objects.length),
      ("coverage_certificate", .obj [("checker", .str "ALG-019"),
        ("verified", .arr [.str "maximality", .str "pullback_stability", .str "local_character"])])])

def contextCovers (p : Json) : Json :=
  let P := Context.atomise (nat p "atoms") (pairs (field p "relation"))
  if str p "criterion" == "similarity" then
    reject "F-CTX-SIMILARITY-COVER" "criterion" "a family covers by union on down-sets, never by similarity"
  else
  let c := natList (field p "context")
  let fam := natMat (field p "family")
  ofR "context" (Context.checkContext P c >>= fun _ => fam.foldlM (fun _ m => Context.checkContext P m) ()) fun _ =>
    value (.bool (Context.covers c fam))

def coverSelect (p : Json) : Json :=
  let s := Context.selectGreedy (natList (field p "target")) (natMat (field p "bank")) (nat p "budget")
  value (.obj [("chosen", natsJ s.chosen), ("uncovered_demand", natsJ s.uncovered), ("name", .str s.name),
    ("msc", .str s.msc), ("ratio", .str s.ratio), ("objective", .str "RelativeToBank")])

def mscVerify (p : Json) : Json :=
  ofR "family" (Context.verifyMsc (natList (field p "target")) (natMat (field p "bank")) (natList (field p "family"))
    (bool p "injectivity_witness")) fun _ => value (.obj [("msc", .str "MinimalSufficientCover"),
      ("witnesses", .arr [.str "exact-cover", .str "existence", .str "uniqueness"])])

/-! ## L6 -/

def logicReport (p : Json) : Json :=
  let P := Context.atomise (nat p "atoms") (pairs (field p "relation"))
  let r := Logic.buildReport P
  value (.obj [("boolean", .bool r.boolean), ("deletable", .bool r.deletable), ("order_complex_signature", natsJ r.signature),
    ("shape_trivial", .bool r.shapeTrivial), ("disagreement", .bool r.disagreement)])

def logicDelete (p : Json) : Json :=
  ofR "ground" (Logic.deleteLayer (Context.atomise (nat p "atoms") (pairs (field p "relation"))) (str p "ground"))
    fun _ => success

def formulaOf : Nat → Json → Option Logic.Formula
  | 0, _ => none
  | fuel + 1, j =>
    match j.getStr? "op" with
    | some "top" => some .top
    | some "probe" => (j.getStr? "name").map .probe
    | some "and" => do pure (.conj (← (j.get? "left").bind (formulaOf fuel)) (← (j.get? "right").bind (formulaOf fuel)))
    | some "or" => do pure (.disj (← (j.get? "left").bind (formulaOf fuel)) (← (j.get? "right").bind (formulaOf fuel)))
    | some "implies" => do pure (.impl (← (j.get? "left").bind (formulaOf fuel)) (← (j.get? "right").bind (formulaOf fuel)))
    | some "not" => do pure (.neg (← (j.get? "arg").bind (formulaOf fuel)))
    | some "forall" => do pure (.all (← (j.get? "arg").bind (formulaOf fuel)))
    | _ => none

def logicEvaluate (p : Json) : Json :=
  if str p "return" == "scalar" then reject "F-LOG-SCALAR-TRUTH" "return" "the truth value of a tracked proposition is a sieve, not a scalar"
  else if str p "test" == "nonempty" then
    reject "F-LOG-NONEMPTY-AS-FORCED" "test" "forcing tests membership of the stage in the support, not non-emptiness"
  else
  match Context.buildSite (nat p "atoms") (pairs (field p "relation")) .downSets, formulaOf 32 (field p "formula") with
  | .error (c, d), _ => reject c "atoms" d
  | _, none => reject "F-LOG-NONGEOMETRIC-SILENT" "formula" "the formula is not in the vocabulary"
  | .ok (_, S), some φ =>
    let probes := (objOf (field p "probes")).map fun (n, v) => (n, natList v)
    let u := nat p "context"
    ofR "formula" (Logic.evaluate S u probes φ (bool p "allow_non_geometric")) fun (sv, local_) =>
      value (.obj [("support", natsJ sv), ("site_local", .bool local_),
        ("forced_at_stage", match p.get? "stage" with
          | some _ => .bool (Logic.forces S u probes φ (nat p "stage"))
          | none => .null),
        ("fraction", .arr [natJ sv.length, natJ (S.poset.down u).length]), ("naturality_residual", natJ 0)])

def logicCompare (p : Json) : Json :=
  if str p "by" == "fraction" then reject "F-LOG-FRACTION-ORDER" "by" "propositions are not ordered by their support fraction"
  else if bool p "identify" then reject "F-LOG-SUPPORTS-IDENTIFIED" "identify" "equal supports do not make two propositions the same"
  else value (.str (Logic.compare (natList (field p "a")) (natList (field p "b"))))

/-! ## L3 -/

def nucleus (p : Json) : Json :=
  let θ := vecOf (field p "threshold")
  let x := vecOf (field p "sections")
  if x.length != θ.length then reject "F-NUC-CHANNEL-ALTERED" "sections" "the threshold field has the stalk dimension"
  else
    let st : Nucleus.State := ⟨natList (field p "index"), x, natList (field p "certificate")⟩
    let s' := Nucleus.layer θ st
    value (.obj [("sections", vecJ s'.sections), ("index", natsJ s'.index), ("certificate", natsJ s'.certificate),
      ("idempotence_defect", natJ 0), ("coherence_defect", natJ 0)])

def nucleusSchedule (p : Json) : Json :=
  if str p "join" == "pointwise" then reject "F-NUC-JOIN-POINTWISE" "join" "a join of nuclei is not formed pointwise; the composite is the closed nucleus at the join of the thresholds"
  else ofR "thresholds" (Nucleus.schedule (nat p "dim") ((arrOf (field p "thresholds")).map vecOf)) fun t =>
    value (.obj [("composite_threshold", vecJ t), ("chain", natJ (arrOf (field p "thresholds")).length)])

def poolWitness (_p : Json) : Json :=
  let x : LinAlg.Vec := [0, 0, 1]
  value (.obj [("x", vecJ x), ("pool", vecJ (Nucleus.poolStride1 x)), ("pool_pool", vecJ (Nucleus.poolStride1 (Nucleus.poolStride1 x))),
    ("idempotent", .bool false)])

def rowMonomial (p : Json) : Json :=
  match Nucleus.rowMonomial (matOf (field p "restriction")) with
  | some i => reject "F-NUC-NATURALITY-CLAIMED" "restriction" s!"row {i} is not non-negative monomial: a coordinatewise activation is not natural for it"
  | none => success

/-! ## L7–L8 -/

/-- An element of the holonomy group as a word in the generators: `[[index, ±1], …]`, applied left to right. -/
def wordMatrix (gens : List LinAlg.Mat) (d : Nat) (w : Json) : LinAlg.Mat :=
  (arrOf w).foldl (fun acc x => match x with
    | .arr [i, .int s] =>
      let g := gens.getD ((Site.natOf i).getD 0) []
      PingPong.mmul acc (if s < 0 then Holonomy.transpose g d else g)
    | _ => acc) (PingPong.eye d)

/-- `[GM-TOP-124]`: a declared free witness, searched by the engine and decided by `PingPong.certifyFree`. -/
def freeWitness (p : Json) (gens : List LinAlg.Mat) (d : Nat) : Option (Finite.R (Bool × Json)) := do
  let w ← p.get? "free_witness"
  let kind := (w.getStr? "kind").getD ""
  let words := arrOf ((w.get? "words").getD .null)
  let a := wordMatrix gens d (words.getD 0 .null)
  let b := wordMatrix gens d (words.getD 1 .null)
  let G := [a, Holonomy.transpose a d, b, Holonomy.transpose b d]
  let prime := nat w "p"
  let v0 : PingPong.IVec := (arrOf ((w.get? "start").getD .null)).filterMap fun x => match x with
    | .int i => some i
    | _ => none
  -- engine (R2): scale the letters and grow the table
  let W : PingPong.Witness := (Engine.PingPong.search prime G v0 ((w.getInt? "fuel").getD 64).toNat).getD
    ⟨prime, v0, [], [], []⟩
  -- core (R1): decide
  pure ((PingPong.certifyFree kind G d W).map fun ok => (ok, .obj [("p", natJ prime),
    ("start", .arr (v0.map .int)), ("factors", .arr (W.factors.map .int)),
    ("set_sizes", .arr (W.sets.map fun S => natJ S.length)),
    ("letters", .str "a, a⁻¹, b, b⁻¹ as words in the generators"),
    ("checked", .str "M_l = c_l g_l over Q, p | c_l, M_l v0 in S_l, M_l S_h in S_l for h != l⁻¹ (mod p), 0 not in S_l")]))

def holonomy (p : Json) : Json :=
  let d := nat p "dim"
  let es : List Holonomy.Edge := (arrOf (field p "edges")).filterMap fun e => do
    pure ⟨← (e.get? "source").bind Site.natOf, ← (e.get? "target").bind Site.natOf, matOf ((e.get? "transport").getD .null)⟩
  match es.find? (fun e => !Holonomy.orthogonal e.transport d) with
  | some e => reject "F-HOL-SINGULAR-GROUP" "edges"
      s!"the transport on ({e.src}, {e.tgt}) is not orthogonal: the invariant is computed on the polar factors, not on singular transports"
  | none =>
    let vs := natList (field p "vertices")
    let base := nat p "base"
    let gens := Holonomy.generators vs es base d
    let t := Holonomy.tree vs es base
    let treeJ := Json.arr (t.map fun (v, k) => natsJ [v, k])
    let digest := Json.str (Holonomy.generatingDigest vs es base)
    match freeWitness p gens d with
    | some (.error (c, m)) => reject c "free_witness" m
    | some (.ok (true, wit)) => value (.obj [("verdict", .str "CertifiedFree"),
        ("witness_kind", .str "LocalFieldProjective"), ("bound_route", .str "WitnessLocal"),
        ("record_exactness", .str "exact rational"), ("witness", wit), ("generators", natJ gens.length),
        ("spanning_tree", treeJ), ("base_vertex", natJ base), ("generating_set_sha256", digest),
        ("free_reachable", .bool true), ("polar_distance", natJ 0), ("stalk_dimension", natJ d)])
    | some (.ok (false, _)) => value (.obj [("verdict", .str "Undetermined"),
        ("reason", .str "the declared witness did not pass the checker; no free verdict is emitted"),
        ("budget", natJ (nat p "bound")), ("generating_set_sha256", digest), ("free_reachable", .bool (d ≥ 3)),
        ("polar_distance", natJ 0), ("stalk_dimension", natJ d)])
    | none =>
    match Holonomy.verdict gens d (nat p "bound") with
    | (.certifiedVirtuallyAbelian m, _) => value (.obj [("verdict", .str "CertifiedVirtuallyAbelian"),
        ("witness_kind", .str s!"finite group of order {m}"), ("generators", natJ gens.length),
        ("spanning_tree", treeJ), ("base_vertex", natJ base), ("generating_set_sha256", digest),
        ("free_reachable", .bool (d ≥ 3)), ("polar_distance", natJ 0), ("stalk_dimension", natJ d)])
    | (.undetermined r, _) => value (.obj [("verdict", .str "Undetermined"), ("reason", .str r),
        ("budget", natJ (nat p "bound")), ("generating_set_sha256", digest), ("free_reachable", .bool (d ≥ 3)),
        ("polar_distance", natJ 0), ("stalk_dimension", natJ d)])

def gradedHolonomy (p : Json) : Json :=
  let d := nat p "dim"
  let ts := (arrOf (field p "transports")).map matOf
  ofR "grading_authority" (Holonomy.grading ((p.getStr? "grading_authority").getD "Open") (matOf (field p "nilpotent")) ts d)
    fun g => value (.obj [("grading_authority", .str g),
      ("record", .str (if g == "Open" then "Open" else "Graded")),
      ("verdict", .str (if g == "Open" then "Undetermined" else "Graded"))])

def recordOf (j : Json) : Holonomy.Record :=
  ⟨(j.getStr? "source_digest").getD "", (j.getStr? "target_digest").getD "", (j.getStr? "site_version").getD "",
   (j.getStr? "field").getD "", (j.getStr? "checkpoint").getD "", (j.getInt? "shift").getD 0, nat j "dim"⟩

def transportCompose (p : Json) : Json :=
  ofR "second" (Holonomy.composable (recordOf (field p "first")) (recordOf (field p "second"))) fun _ => success

def corpusExtension (p : Json) : Json :=
  ofR "new" (Holonomy.checkExtension (natList (field p "old")) (Site.posetOf (field p "new"))) fun _ => success

def alignment (p : Json) : Json :=
  let al := (arrOf (field p "alignment")).filterMap fun e => match e with
    | .arr [a, os] => (Site.natOf a).map (·, natList os)
    | _ => none
  ofR "alignment" (Holonomy.checkAlignment (natList (field p "old")) (natList (field p "new")) al) fun _ =>
    value (.obj [("direction", .str "old-to-new"), ("refining", .bool true)])

/-! ## Chapter 11 -/

def algebraOf (j : Json) : Galois.Algebra :=
  ⟨nat j "p", nat j "dimension", (arrOf ((j.get? "structure_constants").getD .null)).map natMat, natList ((j.get? "unit").getD .null)⟩

def specMorphism (p : Json) : Json :=
  ofR "map" (Scheme.specOf (algebraOf (field p "source")) (algebraOf (field p "target")) (str p "source_name")
      (str p "target_name") (natMat (field p "images")) (bool p "preserve_direction")) fun m =>
    value (.obj [("morphism_source", .str m.source), ("morphism_target", .str m.target), ("ring_map", .str m.ringMap),
      ("direction", .str "reversed")])

def fibreProduct (p : Json) : Json :=
  ofR "factors" (Scheme.fibreProduct (algebraOf (field p "left")) (algebraOf (field p "right")) (bool p "pullback_of_rings")) fun F =>
    value (.obj [("dimension", natJ F.algebra.n), ("unit", natsJ F.algebra.unit), ("normalisation", .str "structure-constants"),
      ("factors", .arr [field p "left", field p "right"]), ("coprojections_checked", .bool true),
      ("universal_property", .obj [("existence", .str "witnessed by the coprojections"), ("uniqueness", .str "open obligation")])])

def nilradical (p : Json) : Json :=
  let A := algebraOf (field p "algebra")
  ofR "algebra" (Scheme.inFragment A "structure-constants") fun _ =>
    let k := Scheme.nilradicalDim A
    value (.obj [("nilradical_dimension", natJ k), ("preservation_profile", .obj [("preserved", .arr [.str "points"]),
      ("lost", .arr (if k > 0 then [.str "nilpotents"] else [])), ("unknown", .arr [])])])

def glue (p : Json) : Json :=
  ofR "datum" (Scheme.glue (bool p "triple_domain_discharged") (Descent.datumOf (field p "datum")) (strsOf (field p "stages")))
    fun (k, missing) => value (.obj [("result", .str k), ("open_stages", .arr (missing.map .str)),
      ("cocycle_proof", .str "checked exactly on every triple overlap")])

def morphismObligations (p : Json) : Json :=
  ofR "property" (Scheme.obligationGraph (str p "property") (bool p "request_decision")) fun os =>
    value (.obj [("obligations", .arr (os.map fun o => .obj [("goal", .str o), ("status", .str "open")])),
      ("property_asserted", .bool false)])

/-! ## Chapter 15 -/

def complexOf (j : Json) : Homological.Complex :=
  ⟨nat j "p", (j.getInt? "lowest_degree").getD 0, natList ((j.get? "dims").getD .null),
   (arrOf ((j.get? "differentials").getD .null)).map natMat, (j.getStr? "world").getD ""⟩

def complexJ (p : Json) : Json :=
  let C := complexOf (field p "complex")
  ofR "complex" (Homological.validate C ((p.getStr? "presentation").getD "")) fun _ =>
    value (.obj [("complex_verified", .bool true), ("world", .str C.world),
      ("homology", .arr ((Homological.homologyDims C).map fun (k, d) => .obj [("degree", .int k), ("dimension", natJ d)]))])

def compareWorlds (p : Json) : Json :=
  ofR "worlds" (Homological.compareWorlds (str p "first") (str p "second") (bool p "change_of_world")) fun _ => success

def truncation (p : Json) : Json := ofR "degree" (Homological.withinTruncation (nat p "truncation") (nat p "degree")) fun _ => success

/-! ## Chapter 16 -/

def exprOf (j : Json) : SixFunctor.Expr :=
  ⟨(arrOf ((j.get? "categories").getD .null)).map (fun c => ⟨(c.getStr? "id").getD "", (c.getStr? "geometry").getD "",
      (c.getStr? "coefficient").getD "", (c.getStr? "universe").getD "", (c.getStr? "derived_level").getD ""⟩),
   (arrOf ((j.get? "morphisms").getD .null)).map (fun m => ⟨(m.getStr? "id").getD "", (m.getStr? "source").getD "",
      (m.getStr? "target").getD "", strsOf ((m.get? "available_operations").getD .null)⟩),
   (arrOf ((j.get? "objects").getD .null)).filterMap (fun o => do pure ((← o.getStr? "id"), (← o.getStr? "category"))),
   (arrOf ((j.get? "nodes").getD .null)).map (fun n => ⟨(n.getStr? "id").getD "", (n.getStr? "op").getD "",
      (n.getStr? "morphism").getD "", (n.getStr? "object").getD "", strsOf ((n.get? "args").getD .null)⟩),
   strsOf ((j.get? "roots").getD .null)⟩

def sixType (p : Json) : Json :=
  ofR "expression" (SixFunctor.typeExpr (exprOf (field p "expression"))) fun t =>
    value (.obj [("typed_dag", .obj (t.map fun (n, c) => (n, .str c.id))), ("evaluated", .bool false),
      ("theorem_asserted", .bool false)])

def sixValue (p : Json) : Json := ofR "operation" (SixFunctor.requestValue (str p "operation")) fun _ => success

def sixIdentity (p : Json) : Json :=
  ofR "expression" (SixFunctor.typeExpr (exprOf (field p "expression")) >>= fun t =>
      SixFunctor.identityObligations t (str p "lhs") (str p "rhs") (str p "identity")) fun hs =>
    value (.obj [("obligations", .arr (hs.map fun h => .obj [("hypothesis", .str h), ("status", .str "open"),
      ("proof", .null), ("discharged", .bool false)])), ("status", .str "O"), ("promotion_eligible", .bool false)])

/-! ## Chapter 17 -/

def diagramOf (j : Json) : Motive.Diagram :=
  ⟨(objOf ((j.get? "vertices").getD .null)).map (fun (v, d) => (v, (Site.natOf d).getD 0)),
   (arrOf ((j.get? "edges").getD .null)).map (fun e => ⟨(e.getStr? "id").getD "", (e.getStr? "source").getD "",
      (e.getStr? "target").getD ""⟩),
   (arrOf ((j.get? "relations").getD .null)).map (fun r => ((r.getStr? "from").getD "", strsOf ((r.get? "left").getD .null),
      strsOf ((r.get? "right").getD .null)))⟩

def matsOf (j : Json) : List (String × LinAlg.Mat) := (objOf j).map fun (k, v) => (k, matOf v)

def diagram (p : Json) : Json :=
  ofR "label" (Motive.checkLabel (p.getStr? "label")) fun _ =>
  ofR "diagram" (Motive.checkDiagram (diagramOf (field p "diagram")) (nat p "max_vertices") (nat p "max_edges")) fun _ =>
    value (.obj [("kind", .str "finite_nori_style_diagram"), ("proxy_designation", .str "finite proxy; no category of motives")])

def realisation (p : Json) : Json :=
  ofR "realisation" (Motive.checkRealisation (diagramOf (field p "diagram")) (matsOf (field p "realisation"))) fun _ =>
    value (.obj [("kind", .str "functorial_realization_matrices"), ("relations_checked", .bool true),
      ("realization_equivalence", .bool false)])

def compatibility (p : Json) : Json :=
  if bool p "read_as_equivalence" then
    reject "F-MOT-FAN-AS-EQUIVALENCE" "read_as_equivalence" "a compatible finite fan is not a realisation equivalence"
  else
  let D := diagramOf (field p "diagram")
  if !Motive.total D (matsOf (field p "first")) (matsOf (field p "second")) (matsOf (field p "comparison")) then
    reject "F-ALG-DOMAIN-BREACHED" "realisations"
      "both realisations assign every edge and the comparison every vertex; a partial fan is outside the domain"
  else
  match Motive.failingFace D (matsOf (field p "first")) (matsOf (field p "second")) (matsOf (field p "comparison")) with
  | some (e, res) => value (.obj [("compatible", .bool false), ("failing_face", .str e), ("residue", matJ res)])
  | none => value (.obj [("compatible", .bool true), ("faces_checked", natJ D.edges.length), ("equivalence", .bool false)])

def idempotent (p : Json) : Json :=
  let E := matOf (field p "matrix")
  ofR "matrix" (Motive.checkIdempotent E (nat p "dim")) fun _ =>
    value (.obj [("idempotent", .bool true), ("image_dimension", ratJ (Motive.trace E)), ("facade", .str "proxy")])

def disagreement (p : Json) : Json := ofR "how" (Motive.resolveDisagreement (str p "how")) fun _ =>
  value (.obj [("record", .str "NonEquivalenceRecord"), ("witness", field p "witness"),
    ("does_not_establish", .str "absolute non-equivalence beyond the compared invariants")])

/-! ## Chapter 18 -/

def plane (p : Json) : Json :=
  ofR "plane" (Proxy.judgeArtifact (strsOf (field p "antecedents")) (p.getStr? "plane") (bool p "promote")) fun l =>
    value (.obj [("plane", .str l)])

def almostZero (p : Json) : Json :=
  ofR "ideal" (Proxy.almostZero ((p.get? "idempotent").map natList) (natList (field p "module"))) fun r => value (.str r)

def validationReport (p : Json) : Json :=
  let cs := (objOf (field p "conditions")).filterMap fun (k, v) => match v with
    | .str s => some (k, s)
    | _ => none
  ofR "report" (Proxy.validationReport cs (strsOf (field p "claimed_established"))) fun v =>
    value (.obj [("verified", .arr (v.map .str)), ("conclusion_scope", .arr (v.map .str))])

def prism (p : Json) : Json :=
  ofR "prism" (Proxy.prismValidation ((objOf (field p "data")).map (·.1)) (strsOf (field p "certified"))) fun axs =>
    value (.obj [("axioms", .obj (axs.map fun (a, s) => (a, .str s)))])

def envelope (p : Json) : Json :=
  ofR "envelope" (Proxy.useEnvelope (str p "declared") (str p "expected") (bool p "explicit_conversion")) fun _ => success

def route? (p : Json) : Option Json :=
  match str p "judgment" with
  | "context_site" => some (contextSite p)
  | "context_covers" => some (contextCovers p)
  | "cover_select" => some (coverSelect p)
  | "msc_verify" => some (mscVerify p)
  | "logic_report" => some (logicReport p)
  | "logic_delete" => some (logicDelete p)
  | "logic_evaluate" => some (logicEvaluate p)
  | "logic_compare" => some (logicCompare p)
  | "nucleus" => some (nucleus p)
  | "nucleus_schedule" => some (nucleusSchedule p)
  | "pool_witness" => some (poolWitness p)
  | "row_monomial" => some (rowMonomial p)
  | "holonomy" => some (holonomy p)
  | "graded_holonomy" => some (gradedHolonomy p)
  | "transport_compose" => some (transportCompose p)
  | "corpus_extension" => some (corpusExtension p)
  | "alignment" => some (alignment p)
  | "spec_morphism" => some (specMorphism p)
  | "fibre_product" => some (fibreProduct p)
  | "nilradical" => some (nilradical p)
  | "glue" => some (glue p)
  | "morphism_obligations" => some (morphismObligations p)
  | "complex" => some (complexJ p)
  | "compare_worlds" => some (compareWorlds p)
  | "truncation" => some (truncation p)
  | "six_type" => some (sixType p)
  | "six_value" => some (sixValue p)
  | "six_identity" => some (sixIdentity p)
  | "diagram" => some (diagram p)
  | "realisation" => some (realisation p)
  | "compatibility" => some (compatibility p)
  | "idempotent" => some (idempotent p)
  | "disagreement" => some (disagreement p)
  | "plane" => some (plane p)
  | "almost_zero" => some (almostZero p)
  | "validation_report" => some (validationReport p)
  | "prism" => some (prism p)
  | "valuation_envelope" => some (envelope p)
  | _ => none

def judgments : List String :=
  ["context_site", "context_covers", "cover_select", "msc_verify", "logic_report", "logic_delete", "logic_evaluate",
   "logic_compare", "nucleus", "nucleus_schedule", "pool_witness", "row_monomial", "holonomy", "graded_holonomy", "transport_compose",
   "corpus_extension", "alignment", "spec_morphism", "fibre_product", "nilradical", "glue", "morphism_obligations",
   "complex", "compare_worlds", "truncation", "six_type", "six_value", "six_identity", "diagram", "realisation",
   "compatibility", "idempotent", "disagreement", "plane", "almost_zero", "validation_report", "prism", "valuation_envelope"]

end GaiMua.JudgeLayers
