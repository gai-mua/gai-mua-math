import GaiMua.Engine.Server.JudgeMath
import GaiMua.Core.Contracts.Classes
import GaiMua.Core.Kernel.Glue

/-!
# The bounded and heuristic contracts in the engine ring (D31, M2.5-6)

Each route validates its input, searches under its declared bound or budget (ring R2, untrusted), hands every
candidate to the checker of `GaiMua.Contracts.Classes` (ring R1), and returns the class envelope of what the checker
accepted. A request asserting the prohibited conclusion of the frozen ledger is refused (the negative control).
The contracts that elaborate Lean (ALG-114, ALG-116) are served by the kernel service, which owns the elaborator.
-/

namespace GaiMua.JudgeContracts

open GaiMua.Judge GaiMua.LinAlg GaiMua.Contracts.Classes GaiMua.JudgeTopos

def ofR {α : Type} (field : String) (r : Finite.R α) (k : α → Json) : Json :=
  match r with
  | .ok a => k a
  | .error (c, d) => reject c field d

def envelope (r : Finite.R (List (String × Json))) (extra : List (String × Json) := []) : Json :=
  ofR "contract" r fun kvs => value (.obj (kvs ++ extra))

def strL (j : Json) : List String := (arrOf j).filterMap fun x => match x with | .str s => some s | _ => none
def ratOf? (j : Json) : Option Rat := Descent.ratOf j
def claimOf (p : Json) : Option String := p.getStr? "claim"
def budgetOf (p : Json) : Nat := nat p "budget"

/-! ## ALG-011 Failure Minimizer -/

/-- The failure a case produces: its code and its detail (a shrink keeps the same failure, not only its family). -/
def codeOf (q : Json) : Option String :=
  let o := JudgeMath.route q
  if o.getStr? "tag" == some "Rejection" then
    (o.getStr? "code").map fun c => c ++ " | " ++ ((o.getStr? "detail").getD "")
  else none

/-- The value at a dotted path, and the request with the value at that path replaced. -/
def getPath : List String → Json → Json
  | [], j => j
  | k :: ks, j => getPath ks ((j.get? k).getD .null)

def setPath : List String → Json → Json → Json
  | [], _, v => v
  | k :: ks, .obj kvs, v => .obj (kvs.map fun (a, b) => if a == k then (a, setPath ks b v) else (a, b))
  | _, j, _ => j

def withField (q : Json) (k : String) (v : Json) : Json := setPath (k.splitOn ".") q v

/-- Remove one element at a time while the failure reproduces, within `budget` replays. -/
def shrink (q : Json) (k : String) (code : Option String) : Nat → List Json → List Nat → Nat → List Json × List Nat
  | 0, xs, trace, _ => (xs, trace)
  | fuel + 1, xs, trace, i =>
    if i ≥ xs.length then (xs, trace) else
    let ys := xs.eraseIdx i
    if codeOf (withField q k (.arr ys)) == code then shrink q k code fuel ys (trace ++ [i]) i
    else shrink q k code fuel xs trace (i + 1)

def failureMinimizer (p : Json) : Json :=
  let q := sub p "case"
  let k := str p "field"
  let xs := arrOf (getPath (k.splitOn ".") q)
  let code := codeOf q
  -- engine (R2): shrink
  let (ys, trace) := shrink q k code (budgetOf p) xs [] 0
  let small := withField q k (.arr ys)
  -- core (R1): the shrink is replayed and accepted only when it reproduces the failure
  ofR "case" (acceptShrink code (codeOf small) xs.length ys.length) fun () =>
    envelope (heuristic "ALG-011" (budgetOf p) [⟨small, (xs.length - ys.length : Nat), "replayed shrink of the case"⟩]
      (trace.map fun i => s!"removed element at {i}")) [("reproduces", .str (code.getD ""))]

/-! ## ALG-025 Cover-Refinement Planner -/

def coverRefinement (p : Json) : Json :=
  ofR "claim" (refuseClaim (claimOf p) [("ObstructionRemoved", "F-SIT-REFINEMENT-AS-REPAIR",
      "a ranked refinement is not the removal of an obstruction"), ("Recertified", "F-SIT-REFINEMENT-AS-REPAIR",
      "a ranked refinement is not a recertification"), ("RepairedProof", "F-SIT-REFINEMENT-AS-REPAIR",
      "a ranked refinement is not a repaired proof")]) fun () =>
  let N := nerveOf (sub p "nerve")
  if !N.wellFormed then reject "F-OBS-DATUM-INADMISSIBLE" "nerve" "the nerve is not well formed" else
  let δ := N.delta0
  let cat := (arrOf ((p.get? "catalogue").getD .null)).filterMap fun c => do
    pure ((← c.getStr? "id"), matOf ((c.get? "rows").getD .null), (c.getStr? "parent").getD "")
  -- engine (R2): rank by the mass the candidate puts on the essential subspace
  let scored := (cat.take (budgetOf p)).map fun (i, rows, par) =>
    (i, rows, par, (rows.map fun r => normSq (mulVec δ r)).sum)
  let ranked := scored.mergeSort fun a b => a.2.2.2 ≥ b.2.2.2
  -- core (R1): each admitted only if it contributes on the essential subspace
  let admitted := ranked.filter fun (_, rows, _, _) =>
    rows.all (·.length == N.cols) && (Glue.admitRefinement δ rows).toBool
  envelope (heuristic "ALG-025" (budgetOf p)
      (admitted.map fun (i, _, par, s) => ⟨.obj [("candidate", .str i), ("parent", .str par)], s, s!"catalogue:{i}"⟩)
      (ranked.map fun (i, _, _, _) => s!"checked {i}"))
    [("claimed_digest", .str "explicitly unverified: a claimed digest is not lineage")]

/-! ## ALG-026 Hypercover Obligation Generator -/

/-- The non-decreasing `k`-tuples of indices below `n`. -/
def tuples : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => [[]]
  | k + 1, n, lo => (List.range n).filter (· ≥ lo) |>.flatMap fun i => (tuples k n i).map (i :: ·)

def hypercoverObligations (p : Json) : Json :=
  ofR "claim" (refuseClaim (claimOf p) [("Hypercover", "F-SIT-PREFIX-AS-HYPERCOVER",
      "a finite prefix is not a hypercover"), ("Hyperdescent", "F-SIT-DEGREE-ZERO-AS-HYPERDESCENT",
      "a passed degree-zero cover is not hyperdescent")]) fun () =>
  let P := Site.posetOf (sub p "poset")
  let u := nat p "object"
  let cover := Site.natList ((p.get? "cover").getD .null)
  let N := nat p "degree"
  match Site.validatePoset P with
  | .error (c, d) => reject c "poset" d
  | .ok () =>
  if cover.isEmpty || !cover.all (fun g => P.objects.contains g && P.leq g u) then
    reject "F-SIT-SITE-UNCONSTRUCTED" "cover" "the degree-zero cover is missing or names an object not below the base"
  else
  let bound := nat p "resource_bound"
  let all := (List.range (N + 1)).flatMap fun n => (tuples (n + 1) cover.length 0).map (n, ·)
  let kept := all.take bound
  let obs := kept.filterMap fun (n, ix) => do
    let ms := ix.map (cover.getD · 0)
    let m ← ms.tail.foldlM (fun a b => P.meet? a b) (ms.headD u)
    pure (Json.obj [("degree", .int n), ("members", .arr (ms.map fun (x : Nat) => Json.int x)), ("matching_object", .int m),
      ("obligation", .str s!"the matching map onto {m} is covered in degree {n}")])
  envelope (bounded "ALG-026" bound (.arr obs)
      (.obj [("open", .str s!"every degree above {N}"), ("truncated", .bool (kept.length < all.length)),
        ("retained_prefix", .int kept.length)])
      s!"simplicial prefix through degree {N}" ["strict finite poset", "degree-zero cover declared"])

/-! ## ALG-048 Motivic Signature Matcher -/

def sigOf (j : Json) : List (String × Vec) := (objOf j).map fun (k, v) => (k, vecOf v)

def l1 (u v : Vec) : Rat := (List.zipWith (fun a b => if a ≥ b then a - b else b - a) u v).sum

def signatureMatcher (p : Json) : Json :=
  ofR "claim" (refuseClaim (claimOf p) [("Equivalent", "F-MOT-SCORE-AS-SAMENESS",
      "a high score is not an equivalence"), ("CommonMotive", "F-MOT-SCORE-AS-SAMENESS",
      "a high score is not a common motive")]) fun () =>
  let qsig := sigOf (sub p "query")
  let tol := ((p.get? "tolerance").bind ratOf?).getD 0
  let lib := (arrOf ((p.get? "library").getD .null)).filterMap fun e => do
    pure ((← e.getStr? "id"), sigOf ((e.get? "signature").getD .null))
  let bound := nat p "bound"
  let compared := lib.take bound
  let rows := compared.filterMap fun (i, s) => do
    let res ← qsig.mapM fun (ch, v) => do
      let w ← s.lookup ch
      if w.length != v.length then none else pure (ch, l1 v w)
    let total := (res.map (·.2)).sum
    pure (Json.obj [("id", .str i), ("score", ratJ (-total)), ("within_tolerance", .bool (total ≤ tol)),
      ("residuals", .obj (res.map fun (c, r) => (c, ratJ r)))])
  envelope (bounded "ALG-048" bound (.arr rows)
      (.obj [("missing_channel", .arr ((compared.filter fun (_, s) => qsig.any fun (ch, _) => (s.lookup ch).isNone).map
        fun (i, _) => .str i)), ("not_compared", .int (lib.length - compared.length))])
      s!"exact L1 residuals per channel; tolerance {tol.num}/{tol.den}" ["declared finite signatures"])

/-! ## ALG-049 Bridge-Plan Synthesizer -/

def bridgeOf (j : Json) : Option Bridge := do
  pure ⟨← j.getStr? "from", ← j.getStr? "to", ← j.getStr? "theorem", (j.getStr? "source").getD "",
    strL ((j.get? "hypotheses").getD .null), (j.getStr? "strength").getD ""⟩

/-- Breadth-first search for a path of bridges, `fuel` rounds. -/
def bfs (lib : List Bridge) (to : String) : Nat → List (List Bridge) → Option (List Bridge)
  | 0, _ => none
  | fuel + 1, frontier =>
    match frontier.find? fun path => (path.getLast?.map (·.tgt)) == some to with
    | some path => some path
    | none =>
      let next := frontier.flatMap fun path =>
        let here := (path.getLast?.map (·.tgt)).getD ""
        (lib.filter fun b => b.src == here && !(path.any fun x => x.src == b.tgt)).map (path ++ [·])
      if next.isEmpty then none else bfs lib to fuel next

def bridgePlan (p : Json) : Json :=
  ofR "claim" (refuseClaim (claimOf p) [("ConstructedBridge", "F-MOT-PLAN-AS-BRIDGE",
      "a plan is not a constructed bridge")]) fun () =>
  let lib := (arrOf ((p.get? "library").getD .null)).filterMap bridgeOf
  let src := str p "from"
  let tgt := str p "to"
  let start := (lib.filter (·.src == src)).map ([·])
  match bfs lib tgt (budgetOf p) start with
  | none => envelope (heuristic "ALG-049" (budgetOf p) [] [s!"no path from {src} to {tgt} within the budget"])
  | some plan =>
    if !checkPlan src tgt plan then reject "F-MOT-PLAN-AS-BRIDGE" "library" "the plan did not pass the checker" else
    let rec' := Json.obj [("status", .str "R"), ("comparisons", .arr (plan.map (.str ·.theorem_))),
      ("strengths", .arr (plan.map (.str ·.strength))), ("hypotheses", .arr ((plan.flatMap (·.hyps)).map .str))]
    envelope (heuristic "ALG-049" (budgetOf p) [⟨rec', (1 : Rat) / plan.length, String.intercalate "; " (plan.map (·.source))⟩]
      (plan.map fun b => s!"{b.src} -> {b.tgt} by {b.theorem_}"))

/-! ## ALG-053 Differential Candidate Generator -/

def imatOf (j : Json) : IMat := (arrOf j).map fun r => (arrOf r).filterMap fun x => match x with | .int i => some i | _ => none

/-- The matrices with entries in `{-1, 0, 1}` of a shape, in a fixed order, the first `k`. -/
def signMats (rows cols k : Nat) : List IMat :=
  let n := rows * cols
  (List.range (min k (3 ^ n))).map fun code =>
    (List.range rows).map fun i => (List.range cols).map fun j =>
      (((code / 3 ^ (i * cols + j)) % 3 : Nat) : Int) - 1

def differentialCandidates (p : Json) : Json :=
  ofR "claim" (refuseClaim (claimOf p) [("TrueDifferential", "F-HAP-CONSENSUS-AS-TRUTH",
      "a candidate differential is checked, not true"), ("ModelConsensus", "F-HAP-CONSENSUS-AS-TRUTH",
      "the agreement of several models does not make a differential true")]) fun () =>
  let a := nat p "source_dim"
  let b := nat p "target_dim"
  let dOut := imatOf ((p.get? "outgoing").getD .null)
  let c := dOut.length
  let examined := signMats b a (budgetOf p)
  let ok := examined.filter fun d => checkDifferential a b c d dOut
  envelope (heuristic "ALG-053" (budgetOf p)
      ((ok.take 8).map fun d => ⟨.arr (d.map fun r => .arr (r.map .int)), 1, "exhaustive sign search"⟩)
      [s!"examined {examined.length} candidates of shape {b} x {a}", s!"accepted {ok.length}: d_out d_in = 0, d_in != 0"])

/-! ## ALG-063 Valuation Error Propagator -/

def vexprOf : Nat → Json → Option VExpr
  | 0, _ => none
  | fuel + 1, j =>
    match j.getStr? "op" with
    | some "input" => do pure (.input (← j.getInt? "valuation") (← j.getInt? "precision"))
    | some "add" => do pure (.add (← vexprOf fuel (sub j "left")) (← vexprOf fuel (sub j "right")))
    | some "mul" => do pure (.mul (← vexprOf fuel (sub j "left")) (← vexprOf fuel (sub j "right")))
    | some "neg" => do pure (.neg (← vexprOf fuel (sub j "arg")))
    | _ => none

def valuationPropagator (p : Json) : Json :=
  match vexprOf (nat p "bound") (sub p "expression") with
  | none => reject "F-HAP-PRECISION-ABSENT" "expression" "unsupported operation, invalid input envelope or depth beyond the bound"
  | some e =>
    ofR "expression" (envelope' e) fun (l, pr) =>
      envelope (bounded "ALG-063" (nat p "bound") (.obj [("valuation_at_least", .int l), ("absolute_precision", .int pr)])
        (.obj [("unknown", .str "the exact valuation, which may exceed the lower bound")])
        "valuation rules: min for sums, sum for products" ["inputs carry valuation lower bounds and absolute precision"])
where envelope' (e : VExpr) := Contracts.Classes.envelope e (bool p "point_estimate")

/-! ## ALG-066 Prismatic Comparison-Fan Builder -/

def matMulQ (B A : Mat) : Mat :=
  B.map fun r => (List.range ((A.head?.map List.length).getD 0)).map fun j => dot r (A.map (·.getD j 0))

abbrev Comparison := String × String × Mat × List String

def comparisonOf (c : Json) : Option Comparison := do
  pure ((← c.getStr? "from"), (← c.getStr? "to"), matOf ((c.get? "map").getD .null), strL ((c.get? "hypotheses").getD .null))

def fanFind (cs : List Comparison) (f t : String) : Option Mat :=
  (cs.find? fun c => c.1 == f && c.2.1 == t).map (·.2.2.1)

/-- Every face `a → b → c` with a declared `a → c`, and whether it commutes exactly. -/
def fanFaces (cs : List Comparison) : List (String × String × String × Bool) :=
  cs.flatMap fun x => cs.filterMap fun y =>
    if y.1 != x.2.1 then none else (fanFind cs x.1 y.2.1).map fun mac => (x.1, x.2.1, y.2.1, matMulQ y.2.2.1 x.2.2.1 == mac)

def badShape (dims : List (String × Nat)) (c : Comparison) : Bool :=
  let (f, t, m, hs) := c
  hs.isEmpty || (dims.lookup f).isNone || (dims.lookup t).isNone ||
    !(m.length == (dims.lookup t).getD 0 && m.all (·.length == (dims.lookup f).getD 0))

def comparisonFan (p : Json) : Json :=
  ofR "claim" (refuseClaim (claimOf p) [("Unconditional", "F-HAP-EDGE-DISCHARGED",
      "a comparison fan retains its conditional status")]) fun () =>
  let dims := (objOf ((p.get? "channels").getD .null)).filterMap fun (k, v) => (Site.natOf v).map (k, ·)
  let cs := (arrOf ((p.get? "comparisons").getD .null)).filterMap comparisonOf
  match cs.find? (badShape dims) with
  | some (f, t, _, _) => reject "F-HAP-EDGE-DISCHARGED" "comparisons"
      s!"the comparison {f} -> {t} names an undeclared channel, has the wrong shape, or carries no hypotheses"
  | none =>
  let faces := fanFaces cs
  match faces.find? (!·.2.2.2) with
  | some (a, b, c, _) => reject "F-MOT-SHAPE-AS-COMPATIBILITY" "comparisons"
      s!"the face {a} -> {b} -> {c} does not commute; the presence of the face does not make it compatible"
  | none =>
    envelope (bounded "ALG-066" (nat p "bound")
        (.obj [("edges", .arr (cs.map fun (f, t, _, hs) => .obj [("from", .str f), ("to", .str t),
          ("status", .str "Conditional"), ("hypotheses", .arr (hs.map .str))])),
          ("faces_checked", .int faces.length)])
        (.obj [("conditional", .str "every edge holds under its listed hypotheses only")])
        "exact rational comparison maps" ["channels and hypotheses as declared"])

/-! ## ALG-095 Structure-Motif Miner -/

def corpusOf (j : Json) : List (String × List String) :=
  (arrOf j).filterMap fun d => do pure ((← d.getStr? "id"), strL ((d.get? "tokens").getD .null))

abbrev Motif := List String × Nat × List (String × Nat)

def proposalOf (c : Json) : Option Motif := do
  let spans : List (String × Nat) := (arrOf ((c.get? "spans").getD .null)).filterMap fun sp => do
    pure ((← sp.getStr? "document"), (← (sp.get? "offset").bind Site.natOf))
  pure (strL ((c.get? "motif").getD .null), nat c "support", spans)

def motifMiner (p : Json) : Json :=
  ofR "claim" (refuseClaim (claimOf p) [("Important", "F-DER-FREQUENCY-AS-STATUS",
      "frequency is not mathematical importance"), ("True", "F-DER-FREQUENCY-AS-STATUS", "frequency is not truth")]) fun () =>
  let corpus := corpusOf (sub p "corpus")
  let n := nat p "length"
  let minSup := nat p "min_support"
  let grams : List (List String) :=
    (corpus.flatMap fun (_, doc) => (List.range (doc.length + 1 - n)).map fun i => (doc.drop i).take n).eraseDups
  let examined := grams.take (budgetOf p)
  let found : List Motif := examined.filterMap fun g =>
    -- engine (R2): the spans, and the support claimed from them
    let spans := occurrences corpus g
    let s := (spans.map (·.1)).eraseDups.length
    -- core (R1): every span is real and the claimed support is the corpus recount
    if s ≥ minSup && checkMotif corpus g spans s then some (g, s, spans) else none
  -- proposals from outside the engine (a model, a user) are checked by the same checker; rejected ones are listed
  let proposed : List Motif := (arrOf ((p.get? "proposed").getD .null)).filterMap proposalOf
  let checked : List (Motif × Bool) := proposed.map fun m => (m, checkMotif corpus m.1 m.2.2 m.2.1)
  let found := found ++ (checked.filter (·.2)).map (·.1)
  let rejected := (checked.filter (!·.2)).map fun ((g, _, _), _) => Json.arr (g.map .str)
  let ranked := found.mergeSort fun a b => a.2.1 ≥ b.2.1
  envelope (extra := [("rejected_proposals", .arr rejected)]) <| heuristic "ALG-095" (budgetOf p)
      (ranked.map fun (g, s, spans) => ⟨.obj [("motif", .arr (g.map .str)), ("support", .int s),
        ("spans", .arr (spans.map fun (d, i) => .obj [("document", .str d), ("offset", .int i)]))], s,
        s!"corpus spans of {(spans.map (·.1)).eraseDups}"⟩)
      [s!"examined {examined.length} of {grams.length} contiguous {n}-grams", s!"support threshold {minSup}",
       s!"checked {proposed.length} proposals"]

/-! ## ALG-113 Type-Directed Retriever, ALG-125 Strategy-Graph Compiler -/

def cardOf (j : Json) : Option Card := do
  pure ⟨← j.getStr? "name", ← j.getStr? "conclusion", strL ((j.get? "hypotheses").getD .null), (j.getStr? "source").getD ""⟩

def retriever (p : Json) : Json :=
  ofR "claim" (refuseClaim (claimOf p) [("Evidence", "F-DER-SEARCH-AS-EVIDENCE",
      "retrieval relevance is not evidence")]) fun () =>
  let goal := str p "goal"
  let avail := strL ((p.get? "available").getD .null)
  let cards := ((arrOf ((p.get? "corpus").getD .null)).filterMap cardOf).take (budgetOf p)
  let ok := cards.filter (checkRetrieved goal ·)
  let scored := ok.map fun c => (c, ((c.hyps.filter avail.contains).length : Rat) / (max c.hyps.length 1))
  let ranked := scored.mergeSort fun a b => a.2 ≥ b.2
  envelope (heuristic "ALG-113" (budgetOf p)
      (ranked.map fun (c, s) => ⟨.obj [("theorem", .str c.name), ("open_hypotheses",
        .arr ((c.hyps.filter (!avail.contains ·)).map .str))], s, c.source⟩)
      [s!"filtered {cards.length} cards by the exact head {goal}"])

def strategyGraph (p : Json) : Json :=
  ofR "claim" (refuseClaim (claimOf p) [("Proof", "F-DER-STRATEGY-AS-PROOF",
      "a strategy graph is not a proof of the result")]) fun () =>
  let lib := (arrOf ((p.get? "library").getD .null)).filterMap cardOf
  let (edges, missing) := strategy lib (budgetOf p) [str p "goal"]
  envelope (heuristic "ALG-125" (budgetOf p)
      [⟨.obj [("edges", .arr (edges.map fun (g, t) => .obj [("goal", .str g), ("theorem", .str t)])),
        ("missing_bridges", .arr (missing.map .str))], (edges.length : Rat), "theorem library"⟩]
      [s!"backward chaining to depth {budgetOf p}"])

/-! ## ALG-119 Novelty and Duplicate Analyzer -/

def noveltyAnalyzer (p : Json) : Json :=
  ofR "claim" (refuseClaim (claimOf p) [("Equivalent", "F-DER-SIMILARITY-AS-EQUIVALENCE",
      "a similarity score is not an equivalence"), ("Duplicate", "F-DER-SIMILARITY-AS-EQUIVALENCE",
      "a similarity score is not a duplication"), ("Novel", "F-DER-SIMILARITY-AS-EQUIVALENCE",
      "a low similarity is not novelty")]) fun () =>
  let cand := sub p "candidate"
  let name := (cand.getStr? "name").getD ""
  let toks := strL ((cand.get? "tokens").getD .null)
  let corpus := ((arrOf ((p.get? "corpus").getD .null)).filterMap fun d => do
    pure ((← d.getStr? "name"), strL ((d.get? "tokens").getD .null), (d.getStr? "source").getD "")).take (budgetOf p)
  let rows := corpus.map fun (n, ts, src) => let (s, obs) := similarity name n toks ts; (n, s, obs, src)
  let ranked := rows.mergeSort fun a b => a.2.1 ≥ b.2.1
  envelope (heuristic "ALG-119" (budgetOf p)
      (ranked.map fun (n, s, obs, src) => ⟨.obj [("match", .str n), ("similarity", ratJ s),
        ("equivalence_obligations", .arr (obs.map .str))], s, src⟩)
      [s!"compared with {corpus.length} corpus entries by token Jaccard similarity"])

/-! ## The router -/

def route? (p : Json) : Option Json :=
  match str p "judgment" with
  | "failure_minimizer" => some (failureMinimizer p)
  | "cover_refinement_planner" => some (coverRefinement p)
  | "hypercover_obligations" => some (hypercoverObligations p)
  | "signature_matcher" => some (signatureMatcher p)
  | "bridge_plan" => some (bridgePlan p)
  | "differential_candidates" => some (differentialCandidates p)
  | "valuation_propagator" => some (valuationPropagator p)
  | "comparison_fan" => some (comparisonFan p)
  | "motif_miner" => some (motifMiner p)
  | "type_directed_retriever" => some (retriever p)
  | "strategy_graph" => some (strategyGraph p)
  | "novelty_analyzer" => some (noveltyAnalyzer p)
  | _ => none

def judgments : List String := ["failure_minimizer", "cover_refinement_planner", "hypercover_obligations",
  "signature_matcher", "bridge_plan", "differential_candidates", "valuation_propagator", "comparison_fan",
  "motif_miner", "type_directed_retriever", "strategy_graph", "novelty_analyzer", "proof_search", "proof_repair"]

/-- Every judgment: the contracts first, then the router of `GaiMua.JudgeMath`. -/
def route (p : Json) : Json := (route? p).getD (JudgeMath.route p)

end GaiMua.JudgeContracts
