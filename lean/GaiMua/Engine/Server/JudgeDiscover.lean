import GaiMua.Engine.Server.Judge
import GaiMua.Engine.Server.JudgeTopos
import GaiMua.Engine.Server.JudgeAttack
import GaiMua.Core.Discover.Corr
import GaiMua.Core.Discover.GW
import GaiMua.Core.Discover.Separate
import GaiMua.Core.Discover.Obstruction
import GaiMua.Core.Discover.Decompose
import GaiMua.Core.Discover.Loop
import GaiMua.Core.Discover.Formula

/-!
# The `judge` routes of the discovery engine (M4-3)

* `obstruction_space`: the generation space of a kind of certified obstruction, the theorem that certifies the kind,
  its layer, and the theorem of every action (`GaiMua.Discover.ObsKind.space`).
* `corr_span`: a world of correspondences and a list of *terms*; ring R1 checks the world, evaluates every term
  (`evalC`) and the operator `L`, checks that the target is `Λ` (`checkLambda`), and judges the span exactly as
  `span_obstruction` does. When the target is in the span the combination is checked by `checkB`, the finite form
  of conjecture B (`b_sound`); otherwise the dual certificate is a certified `span` obstruction.
* `language_gap`: the same against every term of the language up to a bound (`checkLanguageGap`).
* `forcing_status` (L0, L6): the residue site of a chain of moduli, checked by ALG-019, and the support of the
  statement given the stages with kernel receipts; the top is forced or the unforced stages are a certified forcing
  failure (`topForced_iff`, `GaiMua.Logic.forces_iff_mem`).
* `refinement_useless` (L3): an undecided pair whose local data agree at every prime up to a bound; the certified
  trigger of the change of topology (`refinement_useless_sound`), whose action adds the real place.
* `logic_form` (L8): whether a formula is geometric (`PForm.geometric`); only a geometric conclusion is
  transported along a geometric morphism without an extra condition (`geometric_transport`).
* `determines_mod` (M4-5, the falsifier of a determination conjecture): whether equal local data force
  `s₋ ≡ s₋' (mod q)` on a space of forms (`determinesMod_sound`), or a counterexample pair that is itself a
  certified local-invariant pair.
* `hilbert_reciprocity`: on the nonzero integers of absolute value at most a bound, whether the product of the
  Hilbert symbols computed by ring R1 (`GaiMua.Attack.hilbert`) over the primes dividing `2ab` and the real
  place is `1`; a counterexample otherwise. A test of a sub-conjecture, not a proof of reciprocity.
* `loop_replay` (Chapter 73): a run of the discovery loop as a list of events, replayed by the R1 state machine
  (`GaiMua.Discover.run`); the final state, or the code of the first event that breaks the discipline.
* `determines`: whether the local data at the primes determine the signature on a space of forms
  (`checkDetermines`); when they do not, the engine finds a pair, which `checkLocalInvariant` certifies.
-/

namespace GaiMua.JudgeDiscover

open GaiMua.Judge GaiMua.LinAlg GaiMua.JudgeTopos GaiMua.Discover

def fld (p : Json) (k : String) : Json := (p.get? k).getD .null

def ktermOf : Nat → Json → Option KTerm
  | 0, _ => none
  | fuel + 1, j =>
    match j.getStr? "op" with
    | some "diag" => some .diag
    | some "fdiag" => (fld j "factor" |> natOf).map .fdiag
    | some "add" => do pure (.add (← ktermOf fuel (fld j "left")) (← ktermOf fuel (fld j "right")))
    | some "pull1" => (fld j "class" |> natOf).map .pull₁
    | some "pull2" => (fld j "class" |> natOf).map .pull₂
    | some "cup" => do pure (.cup (← ktermOf fuel (fld j "left")) (← ktermOf fuel (fld j "right")))
    | _ => none

def ctermOf : Nat → Json → Option CTerm
  | 0, _ => none
  | fuel + 1, j =>
    match j.getStr? "op" with
    | some "act" => (ktermOf 64 (fld j "class")).map .act
    | some "comp" => do pure (.comp (← ctermOf fuel (fld j "left")) (← ctermOf fuel (fld j "right")))
    | _ => none

def wtermOf : Nat → Json → Option WTerm
  | 0, _ => none
  | fuel + 1, j =>
    match j.getStr? "op" with
    | some "proj" => (fld j "dim" |> natOf).map .proj
    | some "curve" => (fld j "genus" |> natOf).map .curve
    | some "prod" => do pure (.prod (← wtermOf fuel (fld j "left")) (← wtermOf fuel (fld j "right")))
    | some "abelian" => (fld j "genus" |> natOf).bind fun g => if g ≤ 2 then some (.abelian g) else none
    | some "extend" => do
      let x ← wtermOf fuel (fld j "world")
      let c := fld j "construction"
      let μ ← match c.getStr? "morphism" with
        | some "add" => some KWorld.Morph.add
        | some "sub" => some KWorld.Morph.sub
        | _ => none
      pure (.extend x (.pull μ (← natOf (fld c "class"))))
    | _ => none

/-- A world given by its data (M5, D54): an algebra with Poincaré duality, its declared algebraic classes and,
optionally, declared classes on `X × X`. It stands for every variety whose rational cohomology ring is this algebra and
whose algebraic classes include the declared ones; it is admitted only if `checkWorld` and `checkAlgebra` hold. -/
def givenWorld (j : Json) : Option KWorld := do
  let deg ← (arrOf (fld j "deg")).mapM natOf
  let n := deg.length
  let top ← natOf (fld j "top")
  let mult := (arrOf (fld j "mult")).map matOf
  let w : KWorld := KWorld.mk n deg mult (vecOf (fld j "unit")) top (matOf (fld j "classes"))
    (matOf (fld j "diag")) ((arrOf (fld j "fdiags")).map matOf)
  if w.checkWorld && w.checkAlgebra then some w else some { w with diag := [] }

/-- The world, constructed by ring R1 from its term (nothing of it is supplied), or given by its data and checked. -/
def worldOf (j : Json) : Option KWorld :=
  if j.getStr? "op" == some "given" then givenWorld j else (wtermOf 16 j).map WTerm.eval

def matJ (A : Mat) : Json := .arr (A.map vecJ)

def obstructionSpace (p : Json) : Json :=
  match ObsKind.ofString (str p "kind") with
  | none => reject "F-TGD-GENERATION-UNCERTIFIED" "kind" "not one of the twelve kinds of certified obstruction"
  | some k => value (.obj [("kind", .str (str p "kind")), ("certifier", .str k.certifier), ("layer", .str k.layer),
      ("space", .arr (k.space.map fun a => .obj [("action", .str (reprStr a)), ("theorem", .str a.theorem)]))])

/-- The world as ring R1 constructed it (for the mirror of the search, ring R3, to be checked against). -/
def worldJ (w : KWorld) : Json :=
  .obj [("n", .int w.n), ("deg", .arr (w.deg.map fun d => Json.int (Int.ofNat d))), ("top", .int w.top), ("unit", vecJ w.unit),
    ("classes", matJ w.classes), ("diag", matJ w.diag), ("fdiags", .arr (w.fdiags.map matJ)),
    ("mult", .arr (w.mult.map matJ)), ("admitted", .bool w.checkWorld)]

def corrWorld (p : Json) : Json :=
  match worldOf (fld p "world") with
  | none => reject "F-PRP-OBSTRUCTION-MALFORMED" "world" "a world term"
  | some w => value (worldJ w)

def corrSpan (p : Json) : Json :=
  match worldOf (fld p "world"), ctermOf 64 (fld p "lefschetz"),
      (arrOf (fld p "terms")).mapM (ctermOf 64) with
  | none, _, _ | _, none, _ => reject "F-PRP-OBSTRUCTION-MALFORMED" "world" "a world and the term of L"
  | _, _, none => reject "F-TGD-GENERATOR-SUPPLIED" "terms" "every generator is a term of the language"
  | some w, some L, some ts =>
    if !w.checkWorld then
      reject "F-TGD-WORLD-DECLARATION" "world" "the world is not well formed, or its diagonal does not act as the identity"
    else
    let T := matOf (fld p "target")
    let d := nat p "dim"
    if !checkLambda w (evalC w L) T d then
      reject "F-PRP-OBSTRUCTION-MALFORMED" "target" "the target is not the inverse Λ of the Lefschetz operator"
    else
    let ks := ts.map fun t => flat (evalC w t)
    let req := Json.obj [("generators", .arr (ks.map vecJ)), ("target", vecJ (flat T))]
    let out := JudgeAttack.spanObstruction req
    let v := fld out "value"
    match v.getStr? "class" with
    | some "in-span" =>
      let c := vecOf (fld v "coefficients")
      if checkB w L T d ts c then
        value (.obj [("class", .str "in-span"), ("coefficients", vecJ c), ("b", .bool true),
          ("matrices", .arr (ts.map fun t => matJ (evalC w t))),
          ("reading", .str "Λ is a combination of algebraic correspondences of the language: B holds in the world")])
      else undetermined "the combination did not pass checkB"
    | some "span-obstruction" =>
      value (.obj [("class", .str "span-obstruction"), ("dual_certificate", fld v "dual_certificate"),
        ("pairing", fld v "pairing"), ("matrices", .arr (ts.map fun t => matJ (evalC w t))),
        ("reading", .str "no combination of these terms reaches Λ; a new generator is needed")])
    | _ => out

def languageGap (p : Json) : Json :=
  match worldOf (fld p "world") with
  | none => reject "F-PRP-OBSTRUCTION-MALFORMED" "world" "a world"
  | some w =>
    let m := nat p "classes"
    let f := nat p "factors"
    let k := nat p "cups"
    let comp := bool p "compose"
    let T := matOf (fld p "target")
    let ts := ctermsUpTo m f k comp
    if ts.length > 40000 then
      reject "F-TGD-LANGUAGE-GAP-UNCERTIFIED" "cups" "the language up to this bound exceeds 40000 terms"
    else
    let nn := w.n * w.n
    -- the dual vector: proposed by ring R2 when given, else found by the engine; checked against every term
    let proposed := match p.get? "dual" with
      | some d => some (vecOf d)
      | none =>
        let ks := ts.map fun t => flat (evalC w t)
        (Engine.LinAlg.nullspace ks nn).find? (fun u => Attack.checkSpan ks nn (flat T) u)
    match proposed with
    | some u =>
      if checkLanguageGap w m f k comp T u then
        value (.obj [("class", .str "language-gap"), ("terms", .int ts.length), ("dual_certificate", vecJ u),
          ("reading", .str "no term of the language up to the bound reaches the target; the language must be extended")])
      else undetermined "the dual vector did not pass checkLanguageGap"
    | none => value (.obj [("class", .str "no-gap"), ("terms", .int ts.length),
        ("reading", .str "no dual certificate: the target may be in the span of the language")])

def determines (p : Json) : Json :=
  let es := JudgeAttack.intsOf (fld p "entries")
  let k := nat p "rank"
  let primes := (arrOf (fld p "primes")).filterMap natOf
  if es.isEmpty || es.any (· == 0) || primes.isEmpty || !primes.all Attack.isPrime || k == 0 || k > 6 then
    reject "F-TGD-DETERMINES-UNCHECKED" "entries" "nonzero entries, a rank from 1 to 6 and a nonempty list of primes"
  else if checkDetermines es k primes then
    value (.obj [("class", .str "determined"),
      ("reading", .str "on this space of forms the local data at the primes determine the signature")])
  else
    let fs := multichoose es k
    let pair := fs.findSome? fun f => (fs.find? fun g => localData f primes == localData g primes && Attack.signs f != Attack.signs g).map (f, ·)
    match pair with
    | some (f, g) =>
      if Attack.checkLocalInvariant f g primes then
        value (.obj [("class", .str "local-invariant-obstruction"), ("form", .arr (f.map .int)),
          ("other", .arr (g.map .int)),
          ("reading", .str "equal local data at the listed primes, different signatures: these data do not decide it")])
      else undetermined "the pair did not pass checkLocalInvariant"
    | none => undetermined "no pair found"

def stageJ (s : Stage) : Json := .arr [.int s.1, .int s.2]

def stageOf (j : Json) : Option Stage := match j with
  | .arr [a, b] => do pure ((← natOf a), (← natOf b))
  | _ => none

def forcingStatus (p : Json) : Json :=
  let ms := (arrOf (fld p "chain")).filterMap natOf
  match (arrOf (fld p "receipts")).mapM stageOf with
  | none => reject "F-PRP-OBSTRUCTION-MALFORMED" "receipts" "the receipts are stages [m, r]"
  | some rs =>
    if !chainOk ms then
      reject "F-PRP-OBSTRUCTION-MALFORMED" "chain" "a chain 1 | m₁ | … of prime steps, at most sixteen stages"
    else if rs.any (fun s => !(stages ms).contains s || s == (0, 0)) then
      reject "F-PRP-OBSTRUCTION-MALFORMED" "receipts" "a receipt names a stage of the site"
    else
    let S := residueSite ms
    match Site.validateSieves S with
    | .error (c, d) => reject c "chain" d
    | .ok () =>
      let st := stages ms
      let sup := residueSupport ms rs
      let inSup := fun (s : Stage) => sup.contains (idxOf ms s)
      let base := [("site", .obj [("stages", .arr ((st.filter (· != (0, 0))).map stageJ)),
          ("coverage_certificate", .obj [("checker", .str "ALG-019"),
            ("verified", .arr [.str "maximality", .str "pullback_stability", .str "local_character"])])]),
        ("support", .arr ((st.filter fun s => s != (0, 0) && inSup s).map stageJ))]
      if topForced ms rs then
        value (.obj (("class", .str "forced") :: base ++
          [("reading", .str "the top stage is in the support sieve: the statement is forced (forces_iff_mem)")]))
      else
        value (.obj (("class", .str "forcing-failure") :: base ++
          [("unforced", .arr ((st.filter fun s => s != (0, 0) && !inSup s).map stageJ)),
           ("reading", .str "the top stage is not in the support sieve of the receipts: these stages must still be proved")]))

def refinementUseless (p : Json) : Json :=
  let f := JudgeAttack.intsOf (fld p "form")
  let g := JudgeAttack.intsOf (fld p "other")
  let primes := (arrOf (fld p "primes")).filterMap natOf
  let bound := nat p "bound"
  if f.isEmpty || g.isEmpty || primes.isEmpty || bound < 2 || bound > 200 then
    reject "F-PRP-OBSTRUCTION-MALFORMED" "form" "two forms, a nonempty list of primes and a bound from 2 to 200"
  else if Attack.checkLocalInvariant f g primes && !checkRefinementUseless f g primes bound then
    let sep := (List.range (bound + 1)).filter fun q => Attack.isPrime q && Attack.localAt f q != Attack.localAt g q
    value (.obj [("class", .str "refinable"), ("separating_primes", .arr (sep.map fun q => Json.int (Int.ofNat q))),
      ("reading", .str "a prime up to the bound separates the pair: refine the cover (refine_separates)")])
  else if checkRefinementUseless f g primes bound then
    value (.obj [("class", .str "refinement-useless"), ("bound", .int bound),
      ("reading", .str "no prime up to the bound separates the pair: change the topology (add the real place)")])
  else
    reject "F-PRP-OBSTRUCTION-REFUSED" "form" "the pair is not an undecided pair at the listed primes"

def pformOf : Nat → Json → Option PForm
  | 0, _ => none
  | fuel + 1, j =>
    match j.getStr? "op" with
    | some "atom" => (fld j "index" |> natOf).map .atom
    | some "top" => some .top
    | some "bot" => some .bot
    | some "and" => do pure (.conj (← pformOf fuel (fld j "left")) (← pformOf fuel (fld j "right")))
    | some "or" => do pure (.disj (← pformOf fuel (fld j "left")) (← pformOf fuel (fld j "right")))
    | some "implies" => do pure (.impl (← pformOf fuel (fld j "left")) (← pformOf fuel (fld j "right")))
    | some "not" => (pformOf fuel (fld j "arg")).map PForm.neg
    | _ => none

def logicForm (p : Json) : Json :=
  match pformOf 64 (fld p "formula") with
  | none => reject "F-TGD-LOGIC-UNSOUND" "formula" "not a formula of the propositional fragment"
  | some φ => value (.obj [("geometric", .bool φ.geometric),
      ("reading", .str (if φ.geometric then "geometric: transported along any geometric morphism (geometric_transport)"
        else "not geometric: transported only with a proof of the extra condition"))])

def determinesMod (p : Json) : Json :=
  let es := JudgeAttack.intsOf (fld p "entries")
  let k := nat p "rank"
  let q := nat p "modulus"
  let primes := (arrOf (fld p "primes")).filterMap natOf
  if es.isEmpty || es.any (· == 0) || primes.isEmpty || !primes.all Attack.isPrime || k == 0 || k > 6 || q == 0 then
    reject "F-TGD-DETERMINES-UNCHECKED" "entries" "nonzero entries, a rank from 1 to 6, primes and a positive modulus"
  else if checkDeterminesMod es k primes q then
    value (.obj [("class", .str "holds"), ("modulus", .int q),
      ("reading", .str "equal local data force s₋ ≡ s₋' modulo q on this space (determinesMod_sound)")])
  else
    let fs := multichoose es k
    let pair := fs.findSome? fun f => (fs.find? fun g =>
      localData f primes == localData g primes && negs f % q != negs g % q).map (f, ·)
    match pair with
    | some (f, g) =>
      if Attack.checkLocalInvariant f g primes then
        value (.obj [("class", .str "counterexample"), ("form", .arr (f.map .int)), ("other", .arr (g.map .int)),
          ("negatives", .arr [.int (negs f), .int (negs g)]),
          ("reading", .str "equal local data, s₋ not congruent modulo q: the conjecture fails on this space")])
      else undetermined "the pair did not pass checkLocalInvariant"
    | none => undetermined "no pair found"

/-- The real Hilbert symbol: `−1` exactly when both arguments are negative. -/
def hilbertReal (a b : Int) : Int := if a < 0 && b < 0 then -1 else 1

def reciprocityAt (a b : Int) : Int :=
  let ps := (List.range ((2 * a * b).natAbs + 1)).filter fun q => Attack.isPrime q && (2 * a * b) % (q : Int) == 0
  ps.foldl (fun acc q => acc * Attack.hilbert a b q) (hilbertReal a b)

def hilbertReciprocity (p : Json) : Json :=
  let bound := nat p "bound"
  if bound == 0 || bound > 30 then reject "F-TGD-DETERMINES-UNCHECKED" "bound" "a bound from 1 to 30"
  else
  let xs : List Int := ((List.range (bound + 1)).filter (0 < ·)).flatMap fun (n : Nat) => [Int.ofNat n, -Int.ofNat n]
  match xs.findSome? fun a => (xs.find? fun b => reciprocityAt a b != 1).map (a, ·) with
  | none => value (.obj [("class", .str "holds"), ("bound", .int bound), ("pairs", .int (xs.length * xs.length)),
      ("reading", .str "the product of the computed Hilbert symbols over the places dividing 2ab and infinity is 1")])
  | some (a, b) => value (.obj [("class", .str "counterexample"), ("a", .int a), ("b", .int b),
      ("reading", .str "the product of the computed Hilbert symbols is not 1")])

def actionOf (s : String) : Option Action :=
  [Action.twist, .changeCover, .extendDomain, .modifySection, .refineCover, .enrichStalk, .descendFromPieces,
    .newGenerator, .substituteSearch, .riseSea, .switchSkeleton, .remedyStep, .amplify, .narrowScope, .otherWorld,
    .trivialisingCover, .monodromyInvariant, .changeTopology, .changeInvariant, .decomposeBySupport, .changeMorphism,
    .addBaseChange, .forgeDefinition].find? fun a => (reprStr a).endsWith ("." ++ s)

def cstatusOf : String → Option CStatus
  | "open" => some .open_
  | "tested" => some .tested
  | "proved-in-scope" => some .provedInScope
  | "refuted" => some .refuted
  | "trivial" => some .trivial
  | _ => none

def eventOf (j : Json) : Option Event :=
  match j.getStr? "event" with
  | some "obstruct" => do pure (.obstruct (← j.getStr? "digest") (← ObsKind.ofString (← j.getStr? "kind")))
  | some "generate" => do pure (.generate (← j.getStr? "digest") (← actionOf (← j.getStr? "action")))
  | some "admit" => do pure (.enter (← j.getStr? "object") (← j.getStr? "receipt"))
  | some "resolve" => do pure (.resolve (← j.getStr? "digest") (← j.getStr? "object"))
  | some "fail" => do pure (.fail (← j.getStr? "code"))
  | some "conjecture" => do pure (.conjecture (← j.getStr? "id") (← cstatusOf (← j.getStr? "status")))
  | some "round" => (fld j "budget" |> natOf).map .round
  | _ => none

def loopReplay (p : Json) : Json :=
  match (arrOf (fld p "events")).mapM eventOf with
  | none => reject "F-PRP-OBSTRUCTION-MALFORMED" "events" "every event is one of the seven of Chapter 73"
  | some es =>
    match run { budget := nat p "budget" } es with
    | .error c => reject c "events" "the run breaks the discipline of the discovery loop"
    | .ok s => value (.obj [("round", .int s.round), ("spent", .int s.spent), ("open", .int s.open_.length),
        ("resolved", .int s.resolved.length), ("admitted", .int s.admitted.length),
        ("residuals", .int s.residuals.length), ("conjectures", .int s.conjectures.length),
        ("reading", .str "the run keeps the discipline: budget, residuals, admission, certified generation")])

/-! ## Graded sparse worlds (M5-K, D54) -/

def svOf (j : Json) : GW.SV := (arrOf j).filterMap fun e => match e with
  | .arr [i, x] => do pure ((← natOf i), (← Descent.ratOf x))
  | _ => none

def smOf (j : Json) : GW.SM := (arrOf j).filterMap fun e => match e with
  | .arr [i, k, x] => do pure ((← natOf i), (← natOf k), (← Descent.ratOf x))
  | _ => none

/-- A graded sparse world from its term: `proj`, `curve`, `prod`, `abelian` (`g ≤ 5`), or given by sparse data. -/
def gwOf : Nat → Json → Option GW.GWorld
  | 0, _ => none
  | fuel + 1, j =>
    match j.getStr? "op" with
    | some "proj" => (fld j "dim" |> natOf).map GW.proj
    | some "curve" => (fld j "genus" |> natOf).map GW.curve
    | some "abelian" => (fld j "genus" |> natOf).bind fun g => if g ≤ 5 then some (GW.abelian g) else none
    | some "prod" => do pure (GW.product (← gwOf fuel (fld j "left")) (← gwOf fuel (fld j "right")))
    | some "extend" => do
      -- only on an abelian world (or an extension of one): the generators are the bits of the basis
      let inner := fld j "world"
      let rec base : Nat → Json → Bool
        | 0, _ => false
        | f + 1, x => x.getStr? "op" == some "abelian" || (x.getStr? "op" == some "extend" && base f (fld x "world"))
      if !base 16 inner then none else
      let x ← gwOf fuel inner
      let c := fld j "construction"
      let σ : Rat ← match c.getStr? "morphism" with
        | some "add" => some 1
        | some "sub" => some (-1)
        | _ => none
      pure (x.extendPull σ (← natOf (fld c "class")))
    | some "given" => do
      let deg ← (arrOf (fld j "deg")).mapM natOf
      let n := deg.length
      let es := smOf (fld j "smult")
      let mult := (Array.range n).map fun a => (Array.range n).map fun b =>
        (es.filter fun (x, _, _) => x == a * n + b).map fun (_, k, v) => (k, v)
      pure ⟨n, deg.toArray, mult, ← natOf (fld j "unit_index"), ← natOf (fld j "top"),
        ((arrOf (fld j "sclasses")).map svOf).toArray, smOf (fld j "sdiag"), ((arrOf (fld j "sfdiags")).map smOf).toArray⟩
    | _ => none

def dmOf (n : Nat) (j : Json) : GW.DM :=
  (smOf j).foldl (fun M (r, c, x) => M.modify r (·.modify c (· + x))) (Array.replicate n (Array.replicate n 0))

def gwWorld (p : Json) : Json :=
  match gwOf 16 (fld p "world") with
  | none => reject "F-PRP-OBSTRUCTION-MALFORMED" "world" "a world term"
  | some w => value (.obj [("n", .int w.n), ("deg", .arr (w.deg.toList.map fun d => Json.int (Int.ofNat d))),
      ("top", .int w.top), ("unit", .int w.unit), ("classes", .int w.classes.size), ("fdiags", .int w.fdiags.size),
      ("admitted", .bool w.checkWorld)])

/-- B in degree `i` on a graded sparse world: the coefficients proposed by ring R2 are checked (`bdeg_sound`), or a
dual vector on the block certifies a `span` obstruction (`bdeg_gap_sound`). -/
def gwSpan (p : Json) : Json :=
  match gwOf 16 (fld p "world"), ctermOf 64 (fld p "lefschetz"), (arrOf (fld p "terms")).mapM (ctermOf 64) with
  | none, _, _ | _, none, _ => reject "F-PRP-OBSTRUCTION-MALFORMED" "world" "a world and the term of L"
  | _, _, none => reject "F-TGD-GENERATOR-SUPPLIED" "terms" "every generator is a term of the language"
  | some w, some L, some ts =>
    let T := dmOf w.n (fld p "target")
    let d := nat p "dim"
    let i := nat p "degree"
    match p.get? "coefficients", p.get? "dual" with
    | some c, _ =>
      if w.checkBdeg L T d i ts (vecOf c) then
        value (.obj [("class", .str "in-span"), ("b", .bool true), ("degree", .int i), ("coefficients", c),
          ("reading", .str "a combination of algebraic correspondences inverts L^(d-i) on H^(2d-i): B in degree i")])
      else reject "F-TGD-GENERATION-UNCERTIFIED" "coefficients" "the combination did not pass checkBdeg"
    | none, some u =>
      if w.checkBdegGap L T d i ts (vecOf u) then
        value (.obj [("class", .str "span-obstruction"), ("degree", .int i), ("dual_certificate", u),
          ("reading", .str "no combination of these terms inverts L^(d-i) on H^(2d-i); a new generator is needed")])
      else reject "F-TGD-GENERATION-UNCERTIFIED" "dual" "the dual vector did not pass checkBdegGap"
    | none, none => reject "F-PRP-OBSTRUCTION-MALFORMED" "coefficients" "coefficients or a dual vector"

/-- A language gap on the block, against every term of the language up to the bound. -/
def gwGap (p : Json) : Json :=
  match gwOf 16 (fld p "world"), ctermOf 64 (fld p "lefschetz") with
  | none, _ | _, none => reject "F-PRP-OBSTRUCTION-MALFORMED" "world" "a world and the term of L"
  | some w, some L =>
    let ts := ctermsUpTo (nat p "classes") (nat p "factors") (nat p "cups") (bool p "compose")
    if ts.length > 40000 then
      reject "F-TGD-LANGUAGE-GAP-UNCERTIFIED" "cups" "the language up to this bound exceeds 40000 terms"
    else if w.checkBdegGap L (dmOf w.n (fld p "target")) (nat p "dim") (nat p "degree") ts (vecOf (fld p "dual")) then
      value (.obj [("class", .str "language-gap"), ("terms", .int ts.length), ("degree", .int (nat p "degree")),
        ("dual_certificate", fld p "dual"),
        ("reading", .str "no term of the language up to the bound inverts L^(d-i) on H^(2d-i); the language must be extended")])
    else undetermined "the dual vector did not pass checkBdegGap against the language"

def route? (p : Json) : Option Json :=
  match str p "judgment" with
  | "obstruction_space" => some (obstructionSpace p)
  | "corr_world" => some (corrWorld p)
  | "corr_span" => some (corrSpan p)
  | "gw_world" => some (gwWorld p)
  | "gw_span" => some (gwSpan p)
  | "gw_gap" => some (gwGap p)
  | "language_gap" => some (languageGap p)
  | "determines" => some (determines p)
  | "determines_mod" => some (determinesMod p)
  | "loop_replay" => some (loopReplay p)
  | "hilbert_reciprocity" => some (hilbertReciprocity p)
  | "forcing_status" => some (forcingStatus p)
  | "refinement_useless" => some (refinementUseless p)
  | "logic_form" => some (logicForm p)
  | _ => none

def judgments : List String := ["obstruction_space", "corr_world", "corr_span", "gw_world", "gw_span", "gw_gap", "language_gap", "determines", "determines_mod", "loop_replay", "hilbert_reciprocity", "forcing_status", "refinement_useless",
  "logic_form"]

end GaiMua.JudgeDiscover
