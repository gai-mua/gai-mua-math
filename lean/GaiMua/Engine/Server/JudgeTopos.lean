import GaiMua.Engine.Server.Judge
import GaiMua.Engine.LinAlg
import GaiMua.Core.Kernel.Obstruction
import GaiMua.Core.Math.Descent
import GaiMua.Core.Kernel.Relative
import GaiMua.Core.Math.Site
import GaiMua.Core.Kernel.Gate

/-!
# The `judge` method for Part IV: the layers of the topos-native kernel

Each route reads its inputs, lets the engine (`GaiMua.Engine.LinAlg`) search where a search is needed, and hands
the result to a checker of `GaiMua.Core`; what is reported is what the checker accepted.
-/

namespace GaiMua.JudgeTopos

open GaiMua.Judge GaiMua.LinAlg

def natJ (n : Nat) : Json := .int n
def ratJ (q : Rat) : Json := Descent.ratJ q
def vecJ (v : Vec) : Json := .arr (v.map ratJ)
def arrOf (j : Json) : List Json := match j with | .arr xs => xs | _ => []
def vecOf (j : Json) : Vec := (arrOf j).filterMap Descent.ratOf
def matOf (j : Json) : Mat := (arrOf j).map vecOf
def natOf (j : Json) : Option Nat := Site.natOf j
def objOf (j : Json) : List (String × Json) := match j with | .obj kvs => kvs | _ => []

/-! ## L5 — the obstruction head (Chapter 32) -/

def nerveOf (j : Json) : Obstruction.Nerve :=
  let vs := (arrOf ((j.get? "vertices").getD .null)).filterMap fun v => do
    pure ((← (v.get? "id").bind natOf), (← (v.get? "dim").bind natOf))
  let es := (arrOf ((j.get? "edges").getD .null)).filterMap fun e => do
    pure ⟨← e.getStr? "id", ← (e.get? "source").bind natOf, ← (e.get? "target").bind natOf,
      ← (e.get? "dim").bind natOf, matOf ((e.get? "restriction_source").getD .null),
      matOf ((e.get? "restriction_target").getD .null)⟩
  let eids := es.map (·.id)
  let ts := (arrOf ((j.get? "triangles").getD .null)).filterMap fun t => do
    let id ← t.getStr? "id"
    let sides := (arrOf ((t.get? "edges").getD .null)).filterMap fun s =>
      match s with
      | .arr [.str e, .int sg] => (eids.idxOf? e).map (·, sg)
      | _ => none
    pure (id, sides)
  ⟨vs, es, ts⟩

/-- The datum in the nerve's orientation: an edge the datum orients the other way has its value negated. -/
def datumVector (N : Obstruction.Nerve) (d : Json) : Option Vec := do
  let vals := objOf ((d.get? "values").getD .null)
  let ori := objOf ((d.get? "orientation").getD .null)
  let parts ← N.edges.mapM fun e => do
    let v := vecOf (← vals.lookup e.id)
    if v.length != e.dim then none
    match (← ori.lookup e.id) with
    | .arr [a, b] =>
      if natOf a == some e.src && natOf b == some e.tgt then some v
      else if natOf a == some e.tgt && natOf b == some e.src then some (v.map (- ·))
      else none
    | _ => none
  pure parts.flatten

def undetermined (reason : String) : Json :=
  value (.obj [("certificate", .obj [("status", .str "Undetermined"), ("reason", .str reason),
      ("categorical_status", .str "Open")]),
    ("decision", .obj [("verdict", .str "NoClaim"), ("gated_on", .str "RightResidual")])])

def blockNorms (N : Obstruction.Nerve) (h : Vec) : List (String × Rat) :=
  N.edges.zipIdx.map fun (e, k) => (e.id, normSq ((h.drop (N.eoff k)).take e.dim))

def obstructionHead (p : Json) : Json :=
  let N := nerveOf (sub p "nerve")
  let d := sub p "datum"
  if (d.get? "vertex_values").isSome || d.getStr? "provenance" == some "Derived" then
    reject "F-OBS-VERTEX-DERIVED" "provenance"
      "the tested cochain is not derived from vertex values: the coboundary of a vertex assignment has residual zero by construction"
  else match Check.check Licence.Records.s_IndependentEdgeDatum d with
  | .error e => undetermined s!"the independent-datum record is incomplete: {e.detail}"
  | .ok () =>
  if !N.wellFormed then reject "F-OBS-DATUM-INADMISSIBLE" "nerve" "the nerve is not well formed"
  else
  let dimOk := match (d.get? "nerve_dimension").bind natOf with
    | some 1 => N.triangles.isEmpty
    | some 2 => !N.triangles.isEmpty
    | _ => false
  if !dimOk then undetermined "the declared nerve dimension does not match the triangles supplied"
  else match datumVector N d with
  | none => undetermined "the datum does not give every edge a value in its stalk with a recorded orientation"
  | some b =>
  let δ := N.delta0
  let n := N.cols
  -- engine (R2): search
  let z : Vec := match N.constantEdgeDim with
    | some k => if N.triangles.isEmpty then [] else
        let D1 := N.delta1 k
        ((Engine.LinAlg.solve (Engine.LinAlg.matMul D1 (Engine.LinAlg.transpose D1 N.rows) D1.length)
          (mulVec D1 b) D1.length).getD [])
    | none => []
  let cert0 : Obstruction.Certificate := ⟨[], [], z, [], [], []⟩
  let b' := Obstruction.cocyclePart N b cert0
  match Engine.LinAlg.leastSquares δ n b' with
  | none => undetermined "the certificate-mode solve did not return a reconstruction"
  | some (x, h) =>
  let ker := Engine.LinAlg.nullspace δ n
  let proj := (Engine.LinAlg.projectCoeffs ker x).getD []
  let cycles := Engine.LinAlg.nullspace (Engine.LinAlg.transpose δ n) N.rows
  let cert : Obstruction.Certificate := ⟨x, h, z, ker, proj, cycles⟩
  -- core (R1): check
  if !Obstruction.checks N b cert then undetermined "the certificate did not pass the checker; no class is reported"
  else
  let right := normSq h
  let total := normSq b
  let normalised := if total == 0 then 0 else right / total
  let curl := if N.triangles.isEmpty then none else some (normSq (vsub b b'))
  let left := normSq (combo ker proj n)
  let blame := blockNorms N h
  let constant := N.vertices.all (·.2 == 1) && N.edges.all (·.dim == 1)
  let trunc := (d.getStr? "truncation_hypothesis").getD "NotHeld"
  let certificate := Json.obj <| [
    ("status", .str "CertifiedExactCocycle"),
    ("indexed_degree", natJ (if N.triangles.isEmpty then 1 else 2)),
    ("coherence_degree", natJ 1),
    ("totalisation", .str (if trunc == "Declared" then "Complete" else "Partial")),
    ("truncation_hypothesis", .str (if trunc == "Declared" then "Declared" else "NotHeld")),
    ("capacity_regime", .str (if constant then "CycleRank" else "HeterogeneousRank")),
    ("curl_residual", match curl with | some c => .obj [("squared", ratJ c)] | none => .null),
    ("global_sections_dim", natJ ker.length),
    ("obstruction_space_dim", natJ (N.rows - (n - ker.length))),
    ("blame", .obj (blame.map fun (e, q) => (e, ratJ q))),
    ("cycle_spectrum", .obj (cycles.zipIdx.map fun (w, i) => (s!"cycle-{i}", ratJ (dot w b')))),
    ("kernel_side", .str (if ker.isEmpty then "injective coboundary"
      else "structurally obstructed: the global sections are non-trivial, so the coboundary is not an almost isomorphism")),
    ("conclusion", .str (if right == 0 then "the supplied datum is representable on this nerve; the certificate is silent"
      else "the supplied edge datum is not the coboundary of any vertex assignment")),
    ("does_not_establish", .str "that the sheaf has no global section, or that any answer is false or true"),
    ("solve_report", .obj [("mode", .str "Certificate"), ("method", .str "exact elimination over Q"),
      ("converged", .bool true), ("checked", .arr [.str "transpose(delta0) h = 0", .str "b' = delta0 x + h",
        .str "delta1 b' = 0", .str "kernel witness", .str "projection of the reconstruction"])])] ++
    Readout.twoSided right normalised total left ker h
  let ths := vecOf ((p.get? "thresholds").getD .null)
  let t1 := ths.getD 0 0
  let t2 := ths.getD 1 0
  let lt := ((p.get? "left_threshold").bind Descent.ratOf).getD 0
  let dec := Readout.decision normalised left t1 t2 lt
  let verdict := match dec.verdict with
    | .answerDirectly => "AnswerDirectly" | .conflictReport => "ConflictReport" | .abstain => "Abstain"
  let maxBlame := blame.foldl (fun m (_, q) => if q > m then q else m) 0
  let conflicting := (blame.filter fun (_, q) => q == maxBlame && q > 0).map (·.1)
  let passed := dec.released
  let decision := Json.obj ([("thresholds", vecJ ths), ("verdict", .str verdict), ("gated_on", .str "RightResidual"),
    ("reconstruction_gate", .str (if passed then "Passed" else "Suppressed")), ("left_threshold", ratJ lt)] ++
    (if verdict == "AnswerDirectly" then [] else [("conflicting_edges", .arr (conflicting.map .str))]) ++
    (if passed then [("reconstruction", vecJ x)] else []))
  value (.obj [("certificate", certificate), ("decision", decision)])

/-! ## Chapter 36 — the advantage on a rollout nerve -/

def baselineVariance (p : Json) : Json :=
  if (p.get? "chart_assignment").isNone then
    reject "F-ADV-NERVE-ABSENT" "chart_assignment" "an advantage is computed with the chart assignment that produced its nerve"
  else
  let S := matOf ((p.get? "covariance").getD .null)
  let i := nat p "rollout"
  let ws := objOf ((p.get? "weights").getD .null)
  let bad := ws.find? fun (_, w) =>
    let v := vecOf w
    v.length != S.length || v.getD i 1 != 0 || (v.foldl (· + ·) 0) != 1
  match bad with
  | some (n, _) => reject "F-ADV-NERVE-ABSENT" "weights" s!"the weights {n} are not zero at the rollout and summing to one"
  | none =>
  match Obstruction.reportBaseline S i (bool p "claim_uniform_optimal") with
  | .error (c, d) => reject c "claim_uniform_optimal" d
  | .ok () =>
  value (.obj [("variances", .obj (ws.map fun (n, w) => (n, ratJ (Obstruction.advantageVariance S i (vecOf w))))),
    ("uniform_condition_holds", .bool (Obstruction.uniformCondition S i)),
    ("unbiased", .str "conditionally unbiased: the weights are measurable for the chart assignment and sum to one")])

def effectiveSize (p : Json) : Json :=
  if bool p "use_nominal" then
    reject "F-ADV-NOMINAL-SIZE" "use_nominal" "a variance statement uses the effective size, not the nominal group size"
  else
    let ρ := ((p.get? "rho").bind Descent.ratOf).getD 0
    value (.obj [("nominal", natJ (nat p "group_size")),
      ("effective", ratJ (Obstruction.effectiveSize (nat p "group_size") (nat p "chart_size") ρ))])


/-! ## Problem 21 — the relative obstruction -/

def relativeObstruction (p : Json) : Json :=
  let N := nerveOf (sub p "nerve")
  if !N.wellFormed then reject "F-OBS-DATUM-INADMISSIBLE" "nerve" "the nerve is not well formed"
  else
  let δ := N.delta0
  let n := N.cols
  let sA : List (Nat × Rat) := (arrOf ((p.get? "partial_section").getD .null)).filterMap fun e =>
    match e with
    | .arr [i, v] => do pure ((← natOf i), (← Descent.ratOf v))
    | _ => none
  if !(sA.all (·.1 < n)) || !decide (sA.map (·.1)).Nodup then
    reject "F-OBS-DATUM-INADMISSIBLE" "partial_section" "the partial section names a coordinate outside the nerve or twice"
  else
  let free := (List.range n).filter (Relative.offA sA ·)
  let xt := Relative.extendByZero n sA
  -- engine (R2): solve δ z = −δ x̃ on the coordinates off A, or find the dual vector
  let Mfree : Mat := δ.map fun row => free.map (row.getD · 0)
  let rhs := (mulVec δ xt).map (- ·)
  match Engine.LinAlg.solve Mfree rhs free.length with
  | some z =>
    let x := (List.range n).map fun i => match free.idxOf? i with
      | some k => z.getD k 0
      | none => xt.getD i 0
    if Relative.checkExtension δ n sA x then
      value (.obj [("class", .str "zero"), ("extension", vecJ x),
        ("reading", .str "the partial section extends to a global section on this nerve")])
    else undetermined "the extension did not pass the checker"
  | none =>
    let duals := Engine.LinAlg.nullspace (Engine.LinAlg.transpose Mfree free.length) δ.length
    match duals.find? (Relative.checkDual δ n sA ·) with
    | some w => value (.obj [("class", .str "non-zero"), ("dual_certificate", vecJ w),
        ("pairing", ratJ (dot w (mulVec δ xt))),
        ("reading", .str "a genuine obstruction to extending the partial section; not a validated instrument")])
    | none => undetermined "no dual certificate passed the checker"

/-! ## A budgeted amalgamation search (the checker of Problem 17) -/

def amalgamationSearch (p : Json) : Json :=
  match Site.siteOfJson (sub p "site") with
  | .error (c, d) => reject c "site" d
  | .ok S =>
  let X := Site.presheafOf (sub p "presheaf")
  let u := nat p "object"
  let gens := Site.natList ((p.get? "sieve").getD .null)
  let t := Site.natList ((p.get? "family").getD .null)
  let budget := nat p "budget"
  match Site.validatePresheaf S.poset X with
  | .error (c, d) => reject c "presheaf" d
  | .ok () =>
  if !S.isCovering u gens then reject "F-SIT-UNVALIDATED-SITE" "sieve" "the family is not on a declared covering sieve"
  else
  let space := X.F u
  let examined := space.take budget
  let ok (s : Nat) : Bool := (gens.zip t).all fun (g, v) => X.map? u g s == some v
  match examined.find? ok with
  | some s =>
    if (Site.amalgamations X u gens t).contains s then
      value (.obj [("result", .str "Found"), ("amalgamation", natJ s), ("examined", natJ (examined.idxOf s + 1))])
    else undetermined "the candidate did not pass the checker"
  | none =>
    if budget ≥ space.length then
      value (.obj [("result", .str "NoSolution"), ("examined", natJ space.length), ("space", natJ space.length),
        ("examined_region", .str "the whole space of global sections")])
    else value (.obj [("result", .str "Exhausted"), ("examined", natJ budget),
        ("open_region", natJ (space.length - budget)), ("space", natJ space.length)])

def route? (p : Json) : Option Json :=
  match str p "judgment" with
  | "obstruction_head" => some (obstructionHead p)
  | "baseline_variance" => some (baselineVariance p)
  | "effective_size" => some (effectiveSize p)
  | "relative_obstruction" => some (relativeObstruction p)
  | "amalgamation_search" => some (amalgamationSearch p)
  | _ => none

def judgments : List String := ["obstruction_head", "baseline_variance", "effective_size", "relative_obstruction",
  "amalgamation_search"]

end GaiMua.JudgeTopos
