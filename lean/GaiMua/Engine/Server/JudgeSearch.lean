import GaiMua.Engine.Server.JudgeCycle
import GaiMua.Engine.Server.JudgeContracts
import GaiMua.Engine.Language.ShuntingYard
import GaiMua.Core.Contracts.Search
import GaiMua.Core.Math.Tilt

/-!
# The M3 bounded and heuristic contracts in the engine ring (M3-7)

Sixteen contracts of the frozen register whose substrate M3 supplied. Each route validates its input, searches under
its declared bound or budget (ring R2, untrusted), hands every candidate — its own and any proposal supplied from
outside — to the checker of `GaiMua.Contracts.Search` or `GaiMua.Math.Tilt` (ring R1), and returns the class envelope
of what the checker accepted, listing the rejected proposals. A request asserting the prohibited conclusion of the
frozen ledger is refused with the code of the contract's failure family (the negative control).

| Contract | Judgment | Prohibited conclusion |
|---|---|---|
| ALG-062 | `tilt_untilt` | a bounded correspondence called an exact inverse |
| ALG-074 | `reconstruction_counterexample` | search exhaustion read as reconstruction |
| ALG-082 | `deficit_classifier` | a high-ranked deficit authorising a world |
| ALG-083 | `operator_retriever` | a retrieved operator read as an applicable theorem |
| ALG-086 | `world_router` | a routing score read as world correctness |
| ALG-087 | `bounded_materializer` | a materialised fragment called the world |
| ALG-092 | `event_extractor` | co-occurrence read as an operator |
| ALG-093 | `cognitive_graph` | diagram shape read as commutativity |
| ALG-094 | `adjudicator` | an adjudication outcome promoting a claim |
| ALG-096 | `lexicon_former` | a name assignment creating semantics |
| ALG-097 | `notation_forge` | a notation altering formal meaning |
| ALG-098 | `grammar_synthesizer` | a generated rule trusted before grounding |
| ALG-105 | `cover_planner` | a task partition called a cover without a site contract |
| ALG-106 | `obstruction_analyzer` | a universe shift erasing the obstruction |
| ALG-107 | `descent_planner` | a workflow plan presented as a descent certificate |
| ALG-124 | `v_atlas` | a bounded atlas check read as a diamond |
-/

namespace GaiMua.JudgeSearch

open GaiMua.Judge GaiMua.JudgeContracts GaiMua.JudgeUniverse GaiMua.JudgeTre GaiMua.JudgeLanguage
open GaiMua.Contracts.Classes GaiMua.Contracts.Search GaiMua.Universe.MinimalExtension

def arr (j : Json) : List Json := match j with | .arr xs => xs | _ => []
def natL (j : Json) : List Nat := (arr j).filterMap fun x => match x with | .int i => some i.toNat | _ => none
def ratJ (q : Rat) : Json := .arr [.int q.num, .int q.den]
def ratOf' (j : Json) : Option Rat := match j with
  | .arr [.int a, .int b] => if b == 0 then none else some ((a : Rat) / (b : Rat))
  | .int a => some (a : Rat)
  | _ => none

def ruleOf (j : Json) : Rule := ⟨natL ((j.get? "body").getD .null), natOf j "head"⟩
def rulesOf (j : Json) : List Rule := (arr j).map ruleOf
def worldOf (j : Json) : World :=
  ⟨rulesOf ((j.get? "rules").getD .null), (arr ((j.get? "constraints").getD .null)).map natL,
    natL ((j.get? "vocabulary").getD .null)⟩

def guard (p : Json) (prohibited : List (String × String × String)) (k : Unit → Json) : Json :=
  ofR "claim" (refuseClaim (claimOf p) prohibited) k

/-! ## ALG-062 -/

def tEltOf (j : Json) : Math.Tilt.TElt :=
  (arr j).filterMap fun m => do pure (← ratOf' ((m.get? "e").getD .null), natOf m "c")
def rEltJ (x : Math.Tilt.RElt) : Json := .arr (x.map fun (e, c) => .obj [("e", ratJ e), ("c", .int c)])
def tEltJ (x : Math.Tilt.TElt) : Json := .arr (x.map fun (e, c) => .obj [("e", ratJ e), ("c", .int c)])
def rEltOf (j : Json) : Math.Tilt.RElt :=
  (arr j).filterMap fun m => do pure (← ratOf' ((m.get? "e").getD .null), ((m.getInt? "c").getD 0))

def tiltUntilt (p : Json) : Json :=
  guard p [("ExactInverse", "F-HAP-PRECISION-ABSENT", "a bounded correspondence is not an exact inverse equivalence"),
    ("Perfectoid", "F-HAP-BOUND-EXCEEDED", "a finite-precision computation does not establish perfectoidness")] fun () =>
  let pr := nat p "p"
  let prec := nat p "precision"
  match str p "direction" with
  | "tilt" =>
    ofR "precision" (Math.Tilt.correspond pr .tilt prec 0 [] (rEltOf ((p.get? "element").getD .null))) fun r =>
    match r with
    | .inl t => envelope (bounded "ALG-062" 1 (.obj [("direction", .str "tilt"), ("tilt_mod_t", tEltJ t)])
        (.str "the tilt is exact modulo p and t only") "R/p ≅ R♭/t" ["R = Z_p[p^(1/p^∞)]^, R♭ = F_p[[t^(1/p^∞)]]^"])
    | .inr _ => reject "F-HAP-PRECISION-ABSENT" "direction" "direction and result type disagree"
  | "untilt" =>
    let x := tEltOf ((p.get? "element").getD .null)
    ofR "precision" (Math.Tilt.correspond pr .untilt prec (nat p "input_precision") x []) fun r =>
    match r with
    | .inr y =>
      -- the checker (R1) recomputes with a second lift of every coefficient
      if Math.Tilt.checkSharp pr (prec - 1) x y then
        let mult := (arr ((p.get? "multiplicative_with").getD .null)).map fun z =>
          Math.Tilt.checkMultiplicative pr (prec - 1) ((nat p "input_precision" : Nat) : Rat) x (tEltOf z)
        envelope (bounded "ALG-062" (nat p "input_precision") (.obj [("direction", .str "untilt"), ("sharp", rEltJ y),
            ("lift_independent", .bool true), ("multiplicative_checks", .arr (mult.map Json.bool))])
          (.str s!"x^♯ modulo p^{prec}; higher digits are not determined by the input modulo t^{nat p "input_precision"}")
          s!"p^{prec}" ["R = Z_p[p^(1/p^∞)]^, R♭ = F_p[[t^(1/p^∞)]]^", "pow_lift: p | a - b → p^(m+1) | a^(p^m) - b^(p^m)"])
      else reject "F-HAP-PRECISION-ABSENT" "sharp" "the untilt depends on the lift at this precision"
    | .inl _ => reject "F-HAP-PRECISION-ABSENT" "direction" "direction and result type disagree"
  | d => reject "F-HAP-PRECISION-ABSENT" "direction" s!"{d} is not a direction; tilt or untilt"

/-! ## ALG-074 -/

def groupOf (j : Json) : Group :=
  ⟨natOf j "n", (arr ((j.get? "table").getD .null)).map natL, natOf j "identity"⟩

def reconstructionCounterexample (p : Json) : Json :=
  guard p [("Reconstructs", "F-HAP-SEARCH-AS-ABSENCE", "an exhausted search does not prove reconstruction")] fun () =>
  let claimed := str p "invariant"
  let fam := (arr ((p.get? "family").getD .null)).map fun g => (str g "name", groupOf (sub g "group"))
  let pairs := fam.flatMap fun (a, g) => fam.filterMap fun (b, h) => if a < b then some (a, g, b, h) else none
  let examined := pairs.take (nat p "budget")
  let found := examined.filter fun (_, g, _, h) => collision claimed g h
  envelope <| heuristic "ALG-074" (nat p "budget") (found.map fun (a, _, b, _) =>
      ⟨.obj [("left", .str a), ("right", .str b), ("agree_on", .str claimed), ("distinguished_by", .str "abelian")],
        1, s!"family members {a} and {b}"⟩)
    [s!"examined {examined.length} of {pairs.length} pairs", s!"claimed invariant {claimed}",
     "collision certified by GaiMua.Contracts.Search.collision_sound"]

/-! ## ALG-124 -/

def atlasOf (j : Json) : Atlas :=
  ⟨natOf j "points", (arr ((j.get? "charts").getD .null)).map natL,
    (arr ((j.get? "relation").getD .null)).filterMap (fun x => match x with | .arr [.int a, .int b] => some (a.toNat, b.toNat) | _ => none),
    str j "topology"⟩

def vAtlas (p : Json) : Json :=
  guard p [("Diamond", "F-DER-BOUNDED-AS-REPRESENTABLE", "a bounded atlas check does not establish a diamond"),
    ("Representable", "F-DER-BOUNDED-AS-REPRESENTABLE", "a bounded atlas check does not establish representability")] fun () =>
  let A := atlasOf (sub p "atlas")
  ofR "atlas" (checkAtlas A (nat p "bound")) fun () =>
  envelope (bounded "ALG-124" (nat p "bound") (.obj [("quotient_classes", .arr (A.classes.map fun c => .arr (c.map (fun (x : Nat) => Json.int x)))),
      ("checks", .arr ([("v_cover", A.cover), ("equivalence", A.equivalence), ("diagonal_monic", A.diagonalMonic)].map
        fun (k, b) => .obj [("check", .str k), ("passed", .bool b)])),
      ("obligations", .arr (atlasObligations.map .str))])
    (.arr (atlasObligations.map .str)) "the finite model of the presentation" ["the charts and the relation are presented"])

/-! ## ALG-082, 083, 086, 087, 094 -/

def deficitClassifier (p : Json) : Json :=
  guard p [("AuthoriseWorld", "F-ENG-DEFICIT-AUTHORISES", "a ranked expressivity deficit does not authorise a new world")] fun () =>
  let W := worldOf (sub p "world")
  let qs := natL ((p.get? "obligations").getD .null)
  let examined := qs.take (nat p "budget")
  let proposed := natL ((p.get? "proposed").getD .null)
  let found := (examined ++ proposed).eraseDups.filter (deficit W)
  let rejected := proposed.filter (!deficit W ·)
  let ranked := found.mergeSort fun a b => impact W a ≥ impact W b
  envelope (extra := [("rejected_proposals", .arr (rejected.map (fun (x : Nat) => Json.int x)))]) <| heuristic "ALG-082" (nat p "budget")
    (ranked.map fun (q : Atom) => ⟨.obj [("deficit", .int q), ("kind", .str "expressivity"), ("blocks_rules", .int (impact W q))],
      (impact W q : Rat), "the world's least model"⟩)
    [s!"examined {examined.length} of {qs.length} obligations", "deficit = not in the least model, constraints holding"]

def operatorOf (j : Json) : Operator :=
  ⟨str j "id", strs j "handles", natL ((j.get? "requires").getD .null), str j "source", str j "basis"⟩

def operatorRetriever (p : Json) : Json :=
  guard p [("ApplicableTheorem", "F-ENG-OPERATOR-AS-THEOREM", "a retrieved operator is a candidate, not an applicable theorem")] fun () =>
  let W := worldOf (sub p "world")
  let kind := str p "deficit_kind"
  let corpus := (arr ((p.get? "corpus").getD .null)).map operatorOf
  let examined := corpus.take (nat p "budget")
  let accepted := examined.filter (operatorOk W kind)
  let rejected := examined.filter (!operatorOk W kind ·)
  envelope (extra := [("rejected", .arr (rejected.map fun o => .obj [("id", .str o.id),
      ("reason", .str (if o.basis == "cooccurrence" then "F-ENG-COOCCURRENCE-AS-OPERATOR" else "requirements or registration"))]))]) <|
    heuristic "ALG-083" (nat p "budget") (accepted.map fun o =>
      ⟨.obj [("operator", .str o.id), ("handles", .str kind), ("reading", .str "an operator candidate, not an applicable theorem")],
        (1 : Rat) / (o.requires.length + 1), o.source⟩)
    [s!"examined {examined.length} of {corpus.length} operators of the approved corpus"]

def worldRouter (p : Json) : Json :=
  guard p [("WorldCorrect", "F-ENG-SCORE-AS-CORRECTNESS", "a routing score does not imply world correctness")] fun () =>
  let goal := nat p "goal"
  let worlds := (arr ((p.get? "worlds").getD .null)).map fun w => (str w "id", rulesOf ((w.get? "rules").getD .null), nat w "cost")
  let examined := worlds.take (nat p "budget")
  let routed := examined.filter fun (_, rs, _) => routes rs goal
  let ranked := routed.mergeSort fun a b => a.2.2 ≤ b.2.2
  envelope <| heuristic "ALG-086" (nat p "budget") (ranked.map fun (i, rs, c) =>
      ⟨.obj [("world", .str i), ("cost", .int c), ("explanation", .str s!"goal {goal} is in the least model of {rs.length} rules")],
        (1 : Rat) / (c + 1), s!"world {i}"⟩)
    [s!"examined {examined.length} of {worlds.length} worlds", "route = the goal derivable (route_sound)"]

/-- The materialiser (R2): rounds of rule application, each atom with the rule that produced it. -/
def materialize (R : List Rule) : Nat → List (Atom × Nat) → List (Atom × Nat)
  | 0, acc => acc
  | n + 1, acc =>
    let seen := acc.map (·.1)
    let new := (R.zipIdx).filterMap fun (r, i) =>
      if r.body.all seen.contains && !seen.contains r.head then some (r.head, i) else none
    let new := new.foldl (fun a (h, i) => if a.any (·.1 == h) then a else a ++ [(h, i)]) []
    if new.isEmpty then acc else materialize R n (acc ++ new)

def boundedMaterializer (p : Json) : Json :=
  guard p [("World", "F-ENG-FRAGMENT-AS-WORLD", "a materialised fragment is not the world"),
    ("Underivable", "F-ENG-FRAGMENT-AS-WORLD", "an atom not materialised within the bound is not shown underivable")] fun () =>
  let R := rulesOf ((p.get? "rules").getD .null)
  let cert := materialize R (nat p "bound") []
  if checkDerivation R cert then
    let focus := natL ((p.get? "focus").getD .null)
    let got := cert.map (·.1)
    envelope (bounded "ALG-087" (nat p "bound") (.obj [("fragment", .arr (cert.map fun (a, i) => .obj [("atom", .int a), ("rule", .int i)]))])
      (.obj [("not_materialised", .arr ((focus.filter (!got.contains ·)).map (fun (x : Nat) => Json.int x)))]) s!"{nat p "bound"} rounds"
      ["the fragment is scoped to the rules supplied"])
  else reject "F-ENG-FRAGMENT-AS-WORLD" "fragment" "the derivation certificate does not check"

def adjudicator (p : Json) : Json :=
  guard p [("Promote", "F-ENG-DEBATE-PROMOTES", "an adjudication outcome does not promote a claim")] fun () =>
  let T₁ := rulesOf ((p.get? "proposal").getD .null)
  let T₂ := rulesOf ((p.get? "result").getD .null)
  let pool := natL ((p.get? "experiments").getD .null)
  let examined := pool.take (nat p "budget")
  let settling := examined.filter (settles T₁ T₂)
  envelope <| heuristic "ALG-094" (nat p "budget") (settling.map fun (e : Atom) =>
      ⟨.obj [("experiment", .int e), ("proposal_predicts", .bool ((cl T₁).contains e)),
        ("result_predicts", .bool ((cl T₂).contains e)), ("reading", .str "the experiment that would settle the disagreement")],
        1, "the two least models"⟩)
    [s!"examined {examined.length} of {pool.length} experiments", "settles = derivable in exactly one (settles_sound)"]

/-! ## ALG-092, 093 -/

def eventOf (j : Json) : Event := ⟨str j "doc", nat j "offset", str j "op", strs j "args", str j "basis"⟩
def eventJ (e : Event) : Json :=
  .obj [("doc", .str e.doc), ("offset", .int e.offset), ("op", .str e.op), ("args", .arr (e.args.map .str))]
def opsOf (j : Json) : List (String × Nat) := (arr j).map fun o => (str o "name", nat o "arity")

/-- The extractor (R2): every occurrence of a registered operator token followed by its arguments. -/
def extract (corpus : Corpus) (ops : List (String × Nat)) : List Event :=
  corpus.flatMap fun (d, toks) => (List.range toks.length).filterMap fun i =>
    match toks[i]? with
    | some t => match ops.lookup t with
      | some k => if i + k < toks.length then some ⟨d, i, t, (toks.drop (i + 1)).take k, "extraction_grammar"⟩ else none
      | none => none
    | none => none

def eventExtractor (p : Json) : Json :=
  guard p [("Operator", "F-ENG-COOCCURRENCE-AS-OPERATOR", "linguistic co-occurrence does not establish an operator")] fun () =>
  let corpus := corpusOf (sub p "corpus")
  let ops := opsOf ((p.get? "operators").getD .null)
  let found := (extract corpus ops).take (nat p "budget")
  let proposed := (arr ((p.get? "proposed").getD .null)).map eventOf
  let ok := (found ++ proposed).filter (checkEvent corpus ops)
  let rejected := proposed.filter (!checkEvent corpus ops ·)
  envelope (extra := [("rejected_proposals", .arr (rejected.map eventJ))]) <| heuristic "ALG-092" (nat p "budget")
    (ok.map fun e => ⟨eventJ e, 1, s!"{e.doc} at token {e.offset}"⟩)
    [s!"extraction grammar: a registered operator token and its arguments", s!"{found.length} events found"]

def cognitiveGraph (p : Json) : Json :=
  guard p [("Commutes", "F-ENG-SHAPE-AS-COMMUTATIVITY", "a diagram's shape does not imply commutativity or a theorem")] fun () =>
  let corpus := corpusOf (sub p "corpus")
  let ops := opsOf ((p.get? "operators").getD .null)
  let events := ((arr ((p.get? "events").getD .null)).map eventOf).filter (checkEvent corpus ops)
  let edges := events.filterMap edgeOf
  let cells := (squares edges).take (nat p "budget")
  envelope (extra := [("edges", .arr (edges.map fun (a, b, s) => .obj [("from", .str a), ("to", .str b), ("attribution", .str s)]))]) <|
    heuristic "ALG-093" (nat p "budget") (cells.map fun c =>
      ⟨.obj [("square", .arr (c.take 4 |>.map .str)), ("attribution", .arr (c.drop 4 |>.map .str)),
        ("reading", .str "a commutativity obligation, not a commuting square")], 1, "attributed edges"⟩)
    [s!"{edges.length} attributed edges", "2-cells from paths with one source and one target"]

/-! ## ALG-096, 097, 098 -/

def lexiconFormer (p : Json) : Json :=
  guard p [("CreatesSemantics", "F-LNG-NAME-AS-SEMANTICS", "a name assignment does not create a denotation")] fun () =>
  let existing := strs p "existing"
  let motifs := (arr ((p.get? "motifs").getD .null)).map fun m =>
    (strs m "motif", (arr ((m.get? "spans").getD .null)).map fun s => (str s "document", nat s "offset"))
  let examined := motifs.take (nat p "budget")
  let ok := examined.filter fun (m, sp) => checkLexeme existing (lexemeForm m) sp
  envelope <| heuristic "ALG-096" (nat p "budget") (ok.map fun (m, sp) =>
      ⟨.obj [("lexeme", .str (lexemeForm m)), ("motif", .arr (m.map .str)),
        ("denotation_contexts", .arr (sp.map fun (d, i) => .obj [("document", .str d), ("offset", .int i)])),
        ("denotation", .str "unassigned: a name is not a denotation")], (sp.length : Rat), "motif spans"⟩)
    [s!"examined {examined.length} motifs", "collision and confusable-skeleton checks"]

open Language.Notation in
/-- The tables of the search: every assignment of the given precedence levels and associativities. -/
def tables (ops : List String) (levels : List Nat) : List Table :=
  ops.foldr (fun o acc => acc.flatMap fun t => levels.flatMap fun l => [.left, .right].map fun a => (o, l, a) :: t) [[]]

def notationForge (p : Json) : Json :=
  guard p [("AltersMeaning", "F-LNG-NOTATION-ALTERS", "a notation proposal renders the formal meaning; it does not change it")] fun () =>
  let corpus := (arr ((p.get? "corpus").getD .null)).filterMap treeOf?
  let cands := (tables (strs p "operators") (natL ((p.get? "levels").getD .null))).take (nat p "budget")
  let proposed := (arr ((p.get? "proposed").getD .null)).map JudgeLanguage.tableOf
  let ok := (cands ++ proposed).filter (Contracts.Search.roundTrips Engine.ShuntingYard.parse · corpus)
  let rejected := proposed.filter (!Contracts.Search.roundTrips Engine.ShuntingYard.parse · corpus)
  let ranked := ok.mergeSort fun a b => Contracts.Search.parens a corpus ≤ Contracts.Search.parens b corpus
  let tJ (t : Language.Notation.Table) : Json := .arr (t.map fun (o, l, a) => .obj [("op", .str o), ("precedence", .int l),
    ("assoc", .str (match a with | .left => "left" | .right => "right" | .none_ => "none"))])
  envelope (extra := [("rejected_proposals", .arr (rejected.map tJ))]) <| heuristic "ALG-097" (nat p "budget")
    ((ranked.take 3).map fun t => ⟨.obj [("table", tJ t), ("parentheses", .int (Contracts.Search.parens t corpus))],
      (1 : Rat) / (Contracts.Search.parens t corpus + 1), "the round-trip corpus"⟩)
    [s!"examined {cands.length} tables", "every corpus tree round-trips under both parsers (roundTrips_sound)"]

def grammarSynthesizer (p : Json) : Json :=
  guard p [("ApplyRule", "F-LNG-RULE-UNGROUNDED", "a generated rule is not applied before its grounding")] fun () =>
  let lexemes := (arr ((p.get? "lexemes").getD .null)).map fun l => (str l "name", strs l "arg_sorts", str l "result")
  let examples := (arr ((p.get? "examples").getD .null)).filterMap fun e => do
    pure (← (e.get? "term").bind termOf?, str e "sort")
  -- candidate packages: the lexicon, and the lexicon without each lexeme, within budget
  let full := lexemes
  let drops := (List.range lexemes.length).map fun i => lexemes.eraseIdx i
  let cands := ([full] ++ drops).take (nat p "budget")
  let pkg (ls : List (String × List String × String)) : Language.Grammar.Package :=
    ⟨str p "version", ls.map fun (n, as, r) => ⟨n, as.map fun s => ([], s), r⟩, false, true⟩
  let ok := cands.filter fun ls => formsExamples (pkg ls) examples
  let ranked := ok.mergeSort fun a b => a.length ≤ b.length
  envelope <| heuristic "ALG-098" (nat p "budget") ((ranked.take 3).map fun ls =>
      ⟨.obj [("constructors", .arr (ls.map fun (n, as, r) => .obj [("name", .str n), ("args", .arr (as.map .str)), ("result", .str r)])),
        ("status", .str "ungrounded: formation and inference rules await grounding")], (1 : Rat) / (ls.length + 1),
        "the lexicon's semantic types"⟩)
    [s!"examined {cands.length} packages", s!"every one of {examples.length} examples formed at its sort"]

/-! ## ALG-105, 106, 107 -/

def patchesOf (j : Json) : List (String × List Nat) := (arr j).map fun q => (str q "id", natL ((q.get? "points").getD .null))

/-- Minimal covers by increasing size, within the budget. -/
def coversUpTo (region : List Nat) (ps : List (String × List Nat)) (budget : Nat) : List (List String) :=
  ((subs (ps.map (·.1))).mergeSort (fun a b => a.length ≤ b.length)).take budget |>.filter (covers region ps)

def coverPlanner (p : Json) : Json :=
  let contract := p.getStr? "site_contract"
  if claimOf p == some "Cover" && contract.isNone then
    reject "F-LNG-PARTITION-AS-COVER" "site_contract" "a task partition is not a mathematical cover without a site contract"
  else
  let region := natL ((p.get? "region").getD .null)
  let ps := patchesOf ((p.get? "patches").getD .null)
  let found := coversUpTo region ps (nat p "budget")
  envelope <| heuristic "ALG-105" (nat p "budget") ((found.take 5).map fun c =>
      ⟨.obj [("patches", .arr (c.map .str)), ("site_contract", match contract with | some s => .str s | none => .null),
        ("reading", .str (if contract.isSome then "a cover candidate under the site contract" else "a task partition"))],
        (1 : Rat) / (c.length + 1), "the patch registry"⟩)
    [s!"examined at most {nat p "budget"} patch subsets", "jointly covering (covers_sound)"]

def sectionsOf (j : Json) : List Section :=
  (arr j).map fun s => (str s "patch", (arr ((s.get? "values").getD .null)).filterMap fun v => match v with
    | .arr [.int x, .int y] => some (x.toNat, y.toNat) | _ => none)

def obstructionAnalyzer (p : Json) : Json :=
  guard p [("ShiftErases", "F-LNG-SHIFT-ERASES", "a universe shift does not erase the original obstruction")] fun () =>
  let ss := sectionsOf ((p.get? "sections").getD .null)
  let declared := nat p "family_size"
  if ss.length != declared then
    reject "F-LNG-SECTIONS-SELECTED" "sections" s!"the analysis takes every local section of the family ({declared}), not {ss.length}"
  else
  let ds := (disagreements ss).take (nat p "budget")
  let cands := ds.flatMap fun (i, j, x) =>
    [⟨.obj [("kind", .str "repair"), ("obstruction", .arr [.str i, .str j, .int x]), ("change", .str s!"align {j} with {i} at {x}"),
        ("retains_obstruction_record", .bool true)], 1, s!"sections {i}, {j}"⟩,
     ⟨.obj [("kind", .str "universe_shift"), ("obstruction", .arr [.str i, .str j, .int x]),
        ("change", .str s!"refine the cover at {x}"), ("retains_obstruction_record", .bool true)], (1 : Rat) / 2, s!"sections {i}, {j}"⟩]
  envelope (extra := [("obstructions", .arr (ds.map fun (i, j, x) => .arr [.str i, .str j, .int x]))]) <|
    heuristic "ALG-106" (nat p "budget") cands
      [s!"all {ss.length} local sections compared on every overlap", "disagreement witnesses (disagreement_sound)"]

def descentPlanner (p : Json) : Json :=
  guard p [("DescentCertificate", "F-LNG-PLAN-AS-CERTIFICATE", "a workflow plan is not a descent certificate"),
    ("Proved", "F-LNG-BUNDLE-AS-PROOF", "a complete bundle without a proof receipt is not proved")] fun () =>
  let ps := patchesOf ((p.get? "patches").getD .null)
  let faces := requiredFaces ps
  let locals := ps.map fun (i, _) => ⟨s!"local:{i}", 0, []⟩
  let facesNodes := faces.map fun f =>
    let parts := (f.splitOn ":").drop 1
    ⟨f, if f.startsWith "pair" then 1 else 2, if f.startsWith "pair" then parts.map (s!"local:{·}")
      else [s!"pair:{parts.getD 0 ""}:{parts.getD 1 ""}", s!"pair:{parts.getD 1 ""}:{parts.getD 2 ""}",
        s!"pair:{parts.getD 0 ""}:{parts.getD 2 ""}"]⟩
  let glue : PlanNode := ⟨"glue", 3, faces⟩
  let plan : List PlanNode := locals ++ facesNodes ++ [glue]
  let proposed : List PlanNode := (arr ((p.get? "proposed").getD .null)).map fun n => ⟨str n "id", nat n "rank", strs n "deps"⟩
  let accepted := checkPlan ps plan
  let propOk := proposed.isEmpty || checkPlan ps proposed
  envelope (extra := [("proposal_accepted", .bool propOk)]) <|
    heuristic "ALG-107" (nat p "budget") (if accepted then [⟨.obj [("dag", .arr (plan.map fun n =>
        .obj [("id", .str n.id), ("rank", .int n.rank), ("deps", .arr (n.deps.map .str))])),
        ("cochain_direction", .str "CANON-013: restriction from U_i to U_ij for i < j"),
        ("reading", .str "a local execution DAG, not a descent certificate")], 1, "the cover's overlaps"⟩] else [])
      [s!"{faces.length} required faces", "ranked local < pair < triple < glue (checkPlan_dag)"]

/-! ## Routing -/

def route? (p : Json) : Option Json :=
  match str p "judgment" with
  | "tilt_untilt" => some (tiltUntilt p)
  | "reconstruction_counterexample" => some (reconstructionCounterexample p)
  | "v_atlas" => some (vAtlas p)
  | "deficit_classifier" => some (deficitClassifier p)
  | "operator_retriever" => some (operatorRetriever p)
  | "world_router" => some (worldRouter p)
  | "bounded_materializer" => some (boundedMaterializer p)
  | "adjudicator" => some (adjudicator p)
  | "event_extractor" => some (eventExtractor p)
  | "cognitive_graph" => some (cognitiveGraph p)
  | "lexicon_former" => some (lexiconFormer p)
  | "notation_forge" => some (notationForge p)
  | "grammar_synthesizer" => some (grammarSynthesizer p)
  | "cover_planner" => some (coverPlanner p)
  | "obstruction_analyzer" => some (obstructionAnalyzer p)
  | "descent_planner" => some (descentPlanner p)
  | _ => none

def judgments : List String :=
  ["tilt_untilt", "reconstruction_counterexample", "v_atlas", "deficit_classifier", "operator_retriever", "world_router",
   "bounded_materializer", "adjudicator", "event_extractor", "cognitive_graph", "lexicon_former", "notation_forge",
   "grammar_synthesizer", "cover_planner", "obstruction_analyzer", "descent_planner"]

def routeAll (p : Json) (kernelHash : String) (authorities : List String) : Json :=
  (route? p).getD (JudgeCycle.routeAll p kernelHash authorities)

end GaiMua.JudgeSearch
