import GaiMua.Engine.Server.JudgeTopos
import GaiMua.Core.Kernel.Sheaf
import GaiMua.Core.Kernel.Glue
import GaiMua.Core.Kernel.Gate
import GaiMua.Core.Math.Subtopos

/-!
# The `judge` method for the exact linear layers: L1 and L2 (Chapter 30), L4 (Chapter 31), the decision gates of
Chapters 32 and 36

Each route reads its inputs, lets the engine (`GaiMua.Engine.LinAlg`) solve where a solve is needed, and reports
what a checker of `GaiMua.Core` accepted.
-/

namespace GaiMua.JudgeLinear

open GaiMua.Judge GaiMua.LinAlg GaiMua.JudgeTopos

def ratOf? (j : Json) : Option Rat := Descent.ratOf j
def ratP (p : Json) (k : String) (d : Rat := 0) : Rat := ((p.get? k).bind ratOf?).getD d
def strList (j : Json) : List String := (arrOf j).filterMap fun x => match x with | .str s => some s | _ => none

def ofR {α : Type} (field : String) (r : Finite.R α) (k : α → Json) : Json :=
  match r with
  | .ok a => k a
  | .error (c, d) => reject c field d

/-! ## L1 — the sheaf embedding -/

def embeddingOf (j : Json) : Sheaf.Embedding :=
  let cells := (arrOf ((j.get? "cells").getD .null)).filterMap fun c => do
    pure ((← c.getStr? "id"), (← (c.get? "dim").bind natOf), (← (c.get? "level").bind natOf))
  let rs := (arrOf ((j.get? "restrictions").getD .null)).filterMap fun r => do
    pure ⟨← r.getStr? "source", ← r.getStr? "target", matOf ((r.get? "map").getD .null)⟩
  ⟨cells, rs⟩

def sheafEmbedding (p : Json) : Json :=
  let E := embeddingOf (sub p "embedding")
  let composites := (arrOf ((p.get? "composites").getD .null)).filterMap fun c => do
    pure ((← c.getStr? "source"), (← c.getStr? "target"))
  ofR "embedding" (Sheaf.validate E composites) fun () =>
  let path := strList ((p.get? "path").getD .null)
  let x := vecOf ((p.get? "section").getD .null)
  let along := if path.length ≥ 2 then E.restrictPath path x else none
  -- the functoriality residual along the path, split after its first step: zero by `restrictPath_append`
  let residual : Option Rat := match path with
    | a :: c :: q => do
      let whole ← E.restrictPath (a :: c :: q) x
      let split ← (E.restrictPath [a, c] x).bind (E.restrictPath (c :: q))
      pure (normSq (vsub whole split))
    | _ => none
  value (.obj ([("cells", natJ E.cells.length), ("restrictions", natJ E.restrictions.length),
      ("schedule", .str "every face stalk strictly smaller than the stalks it restricts from"),
      ("frames", .str "Stiefel: the rows of every restriction are orthonormal"),
      ("composites", .str "derived along paths, never stored")] ++
    (match along with | some v => [("restricted", vecJ v)] | none => []) ++
    (match residual with | some r => [("functoriality_residual", ratJ r)] | none => [])))

/-! ## L2 — transport, the buffer, links and the ring -/

def transport (p : Json) : Json :=
  let ρi := matOf ((p.get? "rho_target").getD .null)
  let ρj := matOf ((p.get? "rho_source").getD .null)
  let x := vecOf ((p.get? "section").getD .null)
  let di := ((ρi.head?).map List.length).getD 0
  ofR "transport" (Sheaf.applyTransport (p.get? "materialised").isSome ρi ρj di x) fun v =>
    value (.obj [("transported", vecJ v), ("form", .str "Factorised")])

def readingsOf (j : Json) : List Sheaf.Reading :=
  (arrOf j).filterMap fun r => do
    pure ⟨← r.getStr? "edge", vecOf ((r.get? "mine").getD .null), vecOf ((r.get? "theirs").getD .null)⟩

def disagreement (p : Json) : Json :=
  ofR "source" (Sheaf.measureDisagreement ((p.getStr? "source").getD "") (readingsOf (sub p "buffer"))) fun d =>
    value (.obj [("disagreement_squared", ratJ d), ("source", .str "PreAggregationBuffer"),
      ("standing", .str "descriptive telemetry: vertex-derived and a coboundary, not independent edge data")])

/-- The §30.11 configuration in general: the aggregate at vertex `i` of its own section and the transported sections
of its neighbours, and the buffer of overlap readings beside it. -/
def descentAttention (p : Json) : Json :=
  match (p.getStr? "base_ring"), (p.getStr? "ring") with
  | some base, some ring =>
    ofR "ring" (Sheaf.checkRing base ring) fun () =>
    let xi := vecOf ((p.get? "section").getD .null)
    let di := xi.length
    let nbs := (arrOf ((p.get? "neighbours").getD .null)).filterMap fun n => do
      pure ((← (n.get? "weight").bind ratOf?), matOf ((n.get? "rho_self_edge").getD .null),
        matOf ((n.get? "rho_neighbour_edge").getD .null), vecOf ((n.get? "section").getD .null),
        (n.getStr? "edge").getD "")
    let selfW := ratP p "self_weight"
    if !Sheaf.rowStochastic (selfW :: nbs.map (·.1)) then
      reject "F-SHF-PROBE-ON-AGGREGATE" "neighbours" "the aggregation weights are non-negative and sum to one"
    else
    let terms := (selfW, xi) :: nbs.map fun (w, ρie, ρje, xj, _) => (w, Sheaf.transport ρie ρje di xj)
    let agg := Sheaf.aggregate di terms
    let buffer : List Sheaf.Reading := nbs.map fun (_, ρie, ρje, xj, e) => ⟨e, mulVec ρie xi, mulVec ρje xj⟩
    value (.obj [("aggregate", vecJ agg),
      ("buffer", .arr (buffer.map fun r => .obj [("edge", .str r.edge), ("mine", vecJ r.mine), ("theirs", vecJ r.theirs)])),
      ("buffer_disagreement_squared", ratJ (Sheaf.disagreement buffer)),
      ("aggregate_records_disagreement", .bool false)])
  | _, _ => reject "F-SHF-SECOND-RING" "ring" "a head names the ring it computes over and the ring declared at L0"

def linkOf (j : Option Json) : Option Sheaf.Link := do
  let l ← j
  match l with
  | .null => none
  | _ => pure ⟨matOf ((l.get? "restriction").getD .null), matOf ((l.get? "projection").getD .null)⟩

def headCompare (p : Json) : Json :=
  ofR "link" (Sheaf.headDefect (linkOf (p.get? "link_a")) (linkOf (p.get? "link_b"))
      (vecOf ((p.get? "output_a").getD .null)) (vecOf ((p.get? "output_b").getD .null))) fun d =>
    value (.obj [("defect_squared", ratJ d), ("measured_in", .str "the shared output stalk, through the declared links")])

/-! ## L4 — the descent solve -/

def glue (p : Json) : Json :=
  let N := nerveOf (sub p "nerve")
  if !N.wellFormed then reject "F-OBS-DATUM-INADMISSIBLE" "nerve" "the nerve is not well formed"
  else
  let step := sub p "step"
  ofR "step" (Glue.stepSize ((step.getStr? "kind").getD "") (ratP step "threshold") (ratP step "raw")) fun τ =>
  ofR "restrictions" (Glue.system (p.get? "restrictions").isSome τ) fun () =>
  let δ := N.delta0
  let n := N.cols
  let b := vecOf ((p.get? "datum").getD .null)
  if b.length != n then reject "F-OBS-DATUM-INADMISSIBLE" "datum" "the datum is a vertex assignment of the nerve"
  else
  -- engine (R2): solve (I + τ δᵀδ) x = b by exact elimination
  let L := Engine.LinAlg.matMul (Engine.LinAlg.transpose δ n) δ n
  let A := (List.range n).map fun i => (List.range n).map fun j =>
    (if i == j then 1 else 0) + τ * ((L.getD i []).getD j 0)
  match Engine.LinAlg.solve A b n with
  | none => undetermined "the oracle solve did not return a solution"
  | some x =>
  -- core (R1): check, in factorised form
  if !Glue.checkGlue δ n τ b x then undetermined "the solution did not pass the checker"
  else
  value (.obj [("solution", vecJ x), ("step_size", ratJ τ),
    ("objective", ratJ (Glue.objective δ τ b x)), ("final_coboundary", ratJ (normSq (mulVec δ x))),
    ("geometry", .str "the restrictions of the embedding the attention layer reads"),
    ("solve_report", .obj [("mode", .str "Oracle"), ("method", .str "exact elimination over Q"),
      ("converged", .bool true), ("final_residual", ratJ 0),
      ("checked", .str "x + tau delta^T (delta x) = b, in factorised form")])])

def refinement (p : Json) : Json :=
  let N := nerveOf (sub p "nerve")
  if !N.wellFormed then reject "F-OBS-DATUM-INADMISSIBLE" "nerve" "the nerve is not well formed"
  else
  let cand := matOf ((p.get? "candidate").getD .null)
  if !cand.all (·.length == N.cols) then
    reject "F-NUC-REFINEMENT-INERT" "candidate" "the candidate rows act on the vertex assignments of the nerve"
  else
  ofR "candidate" (Glue.admitRefinement N.delta0 cand) fun () =>
    value (.obj [("admitted", .bool true), ("contributes_on", .str "EssentialSubspace"),
      ("almost_isomorphism", .str "Open"),
      ("claimed", .str "frame bounds only; the kernel inclusion is declared, not verified")])

/-! ## Chapter 32 — statistics; Chapter 36 — the descent gate -/

def sampleOf (j : Json) : Readout.Sample :=
  ⟨ratP j "residual", (j.get? "solve_report").bind fun r => do
    pure (bool r "converged", ← (r.get? "final_residual").bind ratOf?,
      ← (r.get? "tolerance").bind ratOf?)⟩

def obstructionStatistic (p : Json) : Json :=
  let ss := (arrOf ((p.get? "samples").getD .null)).map sampleOf
  let (inc, exc) := Readout.statistic ss
  value (.obj [("included", natJ inc.length), ("residuals", vecJ inc),
    ("mean", if inc.isEmpty then .null else ratJ (inc.sum / inc.length)),
    ("excluded", .arr (exc.map fun (i, c) => .obj [("sample", natJ i), ("cause", .str c)]))])

def descentGate (p : Json) : Json :=
  let N := nerveOf (sub p "nerve")
  if !N.wellFormed then reject "F-OBS-DATUM-INADMISSIBLE" "nerve" "the nerve is not well formed"
  else
  ofR "condition" (Readout.gateCondition ((p.getStr? "condition").getD "")) fun () =>
  ofR "baseline" (Readout.baselineMode ((p.getStr? "baseline").getD "")) fun () =>
  if bool p "claim_catches_global" then
    reject "F-ADV-GLOBAL-HACK-CLAIMED" "claim_catches_global"
      "a rollout consistent with every context has zero coboundary and survives at every threshold"
  else
  let ε := ratP p "threshold"
  let rs := (arrOf ((p.get? "rollouts").getD .null)).filterMap fun r => do
    pure ((← r.getStr? "id"), vecOf ((r.get? "sections").getD .null), (← (r.get? "reward").bind ratOf?))
  if ε < 0 || !rs.all (·.2.1.length == N.cols) then
    reject "F-ADV-GATE-ON-H1" "rollouts" "each rollout carries a vertex assignment of the nerve, and the tolerance is non-negative"
  else
  let δ := N.delta0
  let gates := rs.map fun (_, s, _) => Readout.survives δ ε s
  let rewards := rs.map (·.2.2)
  let adv := Readout.advantages rewards gates
  let survivors := (rs.zip gates).filterMap fun ((i, _, _), g) => if g then some i else none
  value (.obj [("condition", .str "DegreeZeroCocycle"), ("threshold", ratJ ε),
    ("survivors", .arr (survivors.map .str)),
    ("obstruction_index_squared", .obj (rs.map fun (i, s, _) => (i, ratJ (Readout.oiSq δ s)))),
    ("baseline", ratJ (Readout.baseline rewards)), ("advantages", vecJ adv),
    ("baseline_correction", .str "Applied"),
    ("inflation", ((Readout.inflation rs.length survivors.length).map ratJ).getD Json.null),
    ("global_hack_coverage", .str "None"),
    ("reading", .str "a rollout consistent with every context and false in all of them is not masked at any threshold")])

/-! ## Chapter 12 — Lawvere–Tierney topologies; Chapter 35 — competence regions and experts -/

def tableOf (j : Json) : Subtopos.Table :=
  (arrOf j).filterMap fun e => do
    let u ← (e.get? "object").bind natOf
    let m := (arrOf ((e.get? "map").getD .null)).filterMap fun pr => match pr with
      | .arr [a, b] => some (Site.natList a, Site.natList b)
      | _ => none
    pure (u, m)

def ltTopology (p : Json) : Json :=
  let P := Site.posetOf (sub p "poset")
  let pres := match p.getStr? "presentation" with
    | some "Nucleus" => Subtopos.Presentation.nucleus (p.getStr? "correspondence") (p.getStr? "localic_topos")
    | _ => .endomorphism
  ofR "topology" (Subtopos.checkTopology P pres (tableOf ((p.get? "table").getD .null))) fun () =>
    value (.obj [("topology", .str "LawvereTierney"),
      ("equations", .arr [.str "j ∘ true = true", .str "j ∘ j = j", .str "j ∘ ∧ = ∧ ∘ (j × j)"]),
      ("natural", .bool true)])

def regionOf (p : Json) : Subtopos.Region :=
  match p.get? "region" with
  | some r => .objects (Site.natList r)
  | none => .identifier ((p.getStr? "expert_id").getD "")

def competenceRegion (p : Json) : Json :=
  ofR "region" (Subtopos.checkRegion (Site.posetOf (sub p "poset")) (regionOf p)) fun us =>
    value (.obj [("subterminal", .arr (us.map natJ)), ("kind", .str "SubterminalObject")])

def expertSubtopos (p : Json) : Json :=
  let k := if p.getStr? "kind" == some "Closed" then Subtopos.Kind.closed else .open_
  ofR "kind" (Subtopos.realiseExpert (Site.posetOf (sub p "poset")) (regionOf p) k (bool p "claims_left_extension"))
    fun out => value (.obj (out.map fun (a, b) => (a, .str b)))

def route? (p : Json) : Option Json :=
  match str p "judgment" with
  | "sheaf_embedding" => some (sheafEmbedding p)
  | "overlap_transport" => some (transport p)
  | "buffer_disagreement" => some (disagreement p)
  | "descent_attention" => some (descentAttention p)
  | "head_compare" => some (headCompare p)
  | "descent_solve" => some (glue p)
  | "nerve_refinement" => some (refinement p)
  | "obstruction_statistic" => some (obstructionStatistic p)
  | "descent_gate" => some (descentGate p)
  | "lt_topology" => some (ltTopology p)
  | "competence_region" => some (competenceRegion p)
  | "expert_subtopos" => some (expertSubtopos p)
  | _ => none

def judgments : List String := ["sheaf_embedding", "overlap_transport", "buffer_disagreement", "descent_attention", "head_compare",
  "descent_solve", "nerve_refinement", "obstruction_statistic", "descent_gate", "lt_topology", "competence_region",
  "expert_subtopos"]

end GaiMua.JudgeLinear
