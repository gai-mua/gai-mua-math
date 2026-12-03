module

public import GaiMua.Core.Language.Lexicon

/-!
# Chapter 50: grammar, formation and interpretation

* **Five verdicts** (`[GM-GML-070]`–`[GM-GML-074]`, `[GM-GML-080]`). Parsing, scope checking, formation checking,
  inference checking and package validation are separate verdicts (`Verdicts`); a stage not reached is
  `notAttempted`, and no verdict is derived from another. An expression is raw, scoped or formed by the checks it has
  passed (`stage`), and formation is not derivability. Sorts are package data; structural rules are declared;
  well-formedness is not truth; metatheory is a candidate obligation.
* **Binding and substitution** (`[GM-GML-075]`–`[GM-GML-079]`). Constructors declare their binding signatures; scope
  checking (`scopeCheck`, under the package's shadowing policy) precedes any rule; alpha-insensitivity is declared; a
  substitution carries its contract and is checked for domain and codomain before use, and its application asserts
  neither existence nor preservation.
* **Rules and packages** (`[GM-GML-081]`–`[GM-GML-085]`, `[GM-GML-141]`). A rule is typed data with modes, freshness,
  conversions and evidence; preservation has four separate dispositions; a package moves through the twelve states
  under the four guards (`transition_sound`); a failure certificate is a replay record; a passing suite is evidence
  about its cases; a generated package passes G1–G6, each recorded apart, and static success raises no status.
* **Interpretation and coherence** (`[GM-GML-086]`–`[GM-GML-093]`). An interpretation pins its world; satisfaction
  needs its six conditions; a gap is an obligation; a coherence claim names its relation and an up-to-isomorphism
  diagram carries its isomorphism; unresolved coherence blocks assembly and leaves the fragments; an admitted
  artifact is immutable; a contract says what may be relied on, and fidelity is reported by dimension.
-/

@[expose] public section

namespace GaiMua.Language.Grammar

open Check Identity Universe

/-! ## §50.1 The five verdicts -/

inductive Verdict where
  | accepted | refused (reason : String) | notAttempted
  deriving DecidableEq, Repr

structure Verdicts where
  parse : Verdict
  scope : Verdict
  formation : Verdict
  inference : Verdict
  validation : Verdict
  deriving DecidableEq, Repr

/-- A later stage is attempted only after the earlier ones accept; each verdict is its own. -/
@[gaimua_req "GM-GML-070"]
def checkVerdicts (v : Verdicts) : J Unit := do
  let ok : Verdict → Bool := (· == .accepted)
  req ((ok v.parse || v.scope == .notAttempted) && (ok v.scope || v.formation == .notAttempted) &&
      (ok v.formation || v.inference == .notAttempted)) "F-GRM-STAGES-CONFLATED" "verdicts"
    "a stage is attempted only after the earlier stages accept; a stage not reached is not attempted"

/-- What a verdict is read as: only its own stage. -/
@[gaimua_req "GM-GML-070" "GM-GML-074" "GM-GML-080"]
def readVerdict (stage claimed : String) : J Unit :=
  req (stage == claimed) "F-GRM-STAGES-CONFLATED" "verdict"
    s!"a {stage} verdict is not a {claimed} verdict: well-formed is not true, formed is not derivable"

@[gaimua_req "GM-GML-071"]
def metatheory (route : String) : J Unit :=
  req (!route.isEmpty && route != "architecture") "F-GRM-METATHEOREM-INFERRED" "evidence_route"
    "a metatheoretic property is a candidate obligation with an independent evidence route"

@[gaimua_req "GM-GML-072"]
def sortHierarchy (declaredByPackage : Bool) : J Unit :=
  req declaredByPackage "F-GRM-HIERARCHY-ASSUMED" "sorts"
    "sorts are package data; no universal hierarchy of terms, types, propositions and proofs is imposed"

@[gaimua_req "GM-GML-073"]
def structuralRule (rule : String) (declared : List String) : J Unit :=
  req (declared.contains rule) "F-GRM-STRUCTURAL-ASSUMED" "context_schema" s!"{rule} is used only where the schema declares it"

/-! ## §50.3, §50.5 Binding, scope and formation -/

/-- A term of a binding language: a variable, or a constructor applied to arguments, each argument binding the
variables its constructor's signature declares. -/
inductive Term where
  | var (name : String)
  | con (name : String) (args : List (List (String × String) × Term))

/-- A constructor's declared binding signature: for each argument, the sorts of the binders it introduces and the
sort it must have; and the constructor's result sort. -/
structure ConSig where
  name : String
  args : List (List String × String)
  result : String
  deriving DecidableEq, Repr

structure Package where
  version : String
  constructors : List ConSig
  shadowing : Bool
  alphaInsensitive : Bool
  deriving DecidableEq, Repr

/-- Scope checking under the package's shadowing policy: every variable is bound or in the context; a binder that
shadows a name in scope is refused when shadowing is forbidden. -/
def scopeCheck (pkg : Package) : Nat → List String → Term → Except String Unit
  | 0, _, _ => .error "the expression exceeds the scope-check bound"
  | _, ctx, .var x => if ctx.contains x then .ok () else .error s!"{x} is not in scope"
  | fuel + 1, ctx, .con _ args => args.forM fun (bs, body) => do
    if !pkg.shadowing && bs.any (fun (b, _) => ctx.contains b) then .error "illegal shadowing"
    scopeCheck pkg fuel (bs.map (·.1) ++ ctx) body

/-- The sort of a term under the declared signatures, or a mismatch. -/
def sortOf (pkg : Package) : Nat → List (String × String) → Term → Except String String
  | 0, _, _ => .error "the expression exceeds the formation bound"
  | _, ctx, .var x => match ctx.lookup x with
    | some s => .ok s
    | none => .error s!"{x} has no sort"
  | fuel + 1, ctx, .con c args => do
    let some sig := pkg.constructors.find? (·.name == c) | .error s!"{c} is not a declared constructor"
    if sig.args.length != args.length then .error s!"{c} takes {sig.args.length} arguments"
    for ((bsorts, want), (bs, body)) in sig.args.zip args do
      if bs.map (·.2) != bsorts then .error s!"binder sort mismatch in {c}"
      let got ← sortOf pkg fuel (bs ++ ctx) body
      if got != want then .error s!"argument sort mismatch in {c}: {got} for {want}"
    .ok sig.result

mutual
def termSize : Term → Nat
  | .var _ => 1
  | .con _ args => 1 + argsSize args
def argsSize : List (List (String × String) × Term) → Nat
  | [] => 0
  | (_, t) :: rest => termSize t + argsSize rest
end

/-- The verdicts of the first three stages for an expression: formation only after scope, scope only after parse. -/
def judge (pkg : Package) (parsed : Bool) (ctx : List (String × String)) (t : Term) : Verdicts :=
  let n := termSize t + 1
  if !parsed then ⟨.refused "no parse", .notAttempted, .notAttempted, .notAttempted, .notAttempted⟩
  else match scopeCheck pkg n (ctx.map (·.1)) t with
    | .error e => ⟨.accepted, .refused e, .notAttempted, .notAttempted, .notAttempted⟩
    | .ok () => match sortOf pkg n ctx t with
      | .error e => ⟨.accepted, .accepted, .refused e, .notAttempted, .notAttempted⟩
      | .ok _ => ⟨.accepted, .accepted, .accepted, .notAttempted, .notAttempted⟩

/-- The label of an expression by the checks it has passed. -/
def stage (v : Verdicts) : String :=
  if v.formation == .accepted then "formed" else if v.scope == .accepted then "scoped" else "raw"

/-- The verdicts the checker produces are well ordered. -/
@[gaimua_req "GM-GML-070" "GM-GML-077" "GM-GML-080"]
theorem judge_ordered (pkg : Package) (p : Bool) (ctx : List (String × String)) (t : Term) :
    checkVerdicts (judge pkg p ctx t) = .ok () := by
  unfold judge
  dsimp only
  split
  · rfl
  · split
    · simp [checkVerdicts, req]
    · split <;> simp [checkVerdicts, req]

/-- A formed expression is required; a scoped one is not consumed in its place. -/
@[gaimua_req "GM-GML-080"]
def requireFormed (v : Verdicts) : J Unit :=
  req (stage v == "formed") "F-GRM-SCOPED-AS-FORMED" "stage" s!"a {stage v} expression is not formed"

/-- A rule is applied only to a scoped expression; it repairs nothing. -/
@[gaimua_req "GM-GML-077"]
def applyRule (v : Verdicts) : J Unit :=
  req (v.scope == .accepted) "F-GRM-RULE-REPAIRS" "scope" "binding validation precedes rule application"

@[gaimua_req "GM-GML-075"]
def bindingFrom (source : String) : J Unit :=
  req (source == "declared-signature") "F-GRM-BINDING-INFERRED" "binding"
    "binding is declared by the constructor's signature, not reconstructed from notation"

@[gaimua_req "GM-GML-076"]
def alphaCompare (pkg : Package) : J Unit :=
  req pkg.alphaInsensitive "F-GRM-ALPHA-ASSUMED" "binding" "alpha-insensitivity is a declaration of the package"

/-! ## §50.4 Substitution -/

structure Substitution where
  source : List (String × String)
  target : List (String × String)
  images : List (String × String)
  unmapped : String
  underBinders : String
  order : String
  version : String
  deriving DecidableEq, Repr

/-- A substitution carries its contract; each image has the sort of the variable it replaces in the source context
and lives in the target context; unmapped entries follow the declared treatment. -/
@[gaimua_req "GM-GML-078"]
def checkSubstitution (s : Substitution) : J Unit := do
  req ([s.unmapped, s.underBinders, s.order, s.version].all (!·.isEmpty)) "F-GRM-SUBST-UNCHECKED" "contract"
    "a substitution carries its unmapped treatment, behaviour beneath binders, composition order and version"
  req (s.images.all fun (x, y) => s.source.lookup x == s.target.lookup y && (s.source.lookup x).isSome)
    "F-GRM-SUBST-UNCHECKED" "images" "each image has the sort of its variable and lives in the target context"
  req (s.unmapped != "drop" || s.source.all fun (x, _) => s.images.any (·.1 == x)) "F-GRM-SUBST-UNCHECKED" "unmapped"
    "an unmapped entry is treated as declared"

@[gaimua_req "GM-GML-078"]
theorem checkSubstitution_sound (s : Substitution) (h : checkSubstitution s = .ok ()) :
    ∀ p ∈ s.images, (s.source.lookup p.1).isSome ∧ s.source.lookup p.1 = s.target.lookup p.2 := by
  unfold checkSubstitution at h
  obtain ⟨_, h⟩ := req_bind_ok h
  obtain ⟨h2, _⟩ := req_bind_ok h
  intro p hp
  have := List.all_eq_true.mp h2 p hp
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨this.2, this.1⟩

@[gaimua_req "GM-GML-079"]
def readSubstitution (asWhat : String) : J Unit :=
  req (asWhat == "applied") "F-GRM-SUBST-AS-PRESERVATION" "substitution"
    s!"applying a substitution asserts no {asWhat}"

/-! ## §50.6, §50.7 Rules and packages -/

@[gaimua_req "GM-GML-081"]
def compileRule (modes freshness conversions evidence : List String) (fromDisplay : Bool) : J Unit :=
  req (!fromDisplay && !modes.isEmpty && !evidence.isEmpty && (freshness.length + conversions.length ≥ 0))
    "F-GRM-DISPLAY-CONSUMED" "rule" "a rule is compiled into typed data with modes, freshness, conversions and evidence"

def preservationKinds : List String := ["context", "substitution", "equality", "structural-rule"]

@[gaimua_req "GM-GML-082"]
def checkPreservation (dispositions : List (String × String × String)) : J Unit :=
  req (preservationKinds.all (fun k => (dispositions.filter (·.1 == k)).length == 1) &&
      dispositions.all fun (_, validator, evidence) => !validator.isEmpty && !evidence.isEmpty)
    "F-GRM-PRESERVATION-MERGED" "preservation"
    "context, substitution, equality and structural-rule preservation are four dispositions, each with validator and evidence"

/-- The twelve states of a rule package (§50.7). -/
def states : List String :=
  ["proposed", "parsed", "normalised", "scope-checked", "formation-checked", "validation-pending", "validated",
   "staged", "active", "deprecated", "quarantined", "rejected"]

/-- The guarded transitions. -/
def allowed : String → String → Bool
  | "proposed", t => t == "parsed" || t == "rejected" || t == "quarantined"
  | "parsed", t => t == "normalised" || t == "proposed" || t == "rejected"
  | "normalised", t => t == "scope-checked" || t == "proposed" || t == "rejected"
  | "scope-checked", t => t == "formation-checked" || t == "proposed" || t == "rejected"
  | "formation-checked", t => t == "validation-pending" || t == "proposed" || t == "rejected"
  | "validation-pending", t => t == "validated" || t == "rejected" || t == "quarantined"
  | "validated", t => t == "staged" || t == "rejected"
  | "staged", t => t == "rejected" || t == "validated"
  | "active", t => t == "deprecated"
  | _, _ => false

/-- A transition; activation is the external authority's act, never a step from staging by the package itself. -/
@[gaimua_req "GM-GML-083"]
def transition (current next : String) (validationPassed : Bool) (activatedBy : String) : J Unit := do
  req (next != "active" || (current == "staged" && activatedBy == "activation-authority")) "F-GRM-GUARD-BYPASSED"
    "activation" "staging does not become activation; activation is the activation authority's act"
  req (next == "active" || allowed current next) "F-GRM-GUARD-BYPASSED" "transition"
    s!"{current} → {next} is not a declared transition"
  req (next != "staged" || validationPassed) "F-GRM-GUARD-BYPASSED" "validation" "a validation failure is not bypassed by staging"

@[gaimua_req "GM-GML-083"]
theorem transition_sound (c n : String) (v : Bool) (a : String) (h : transition c n v a = .ok ()) :
    (n = "active" → c = "staged" ∧ a = "activation-authority") ∧ (n = "staged" → v = true) := by
  unfold transition at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨_, h⟩ := req_bind_ok h
  have h3 := req_ok h
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · subst hn; simpa using h1
  · subst hn; simpa using h3

/-- A new package version begins at proposed, whatever its predecessor. -/
@[gaimua_req "GM-GML-083"]
def newVersion (initial : String) : J Unit :=
  req (initial == "proposed") "F-GRM-VERSION-INHERITS" "state" "a derived package version begins at proposed"

@[gaimua_req "GM-GML-084"]
def readCertificate (asWhat : String) : J Unit :=
  req (asWhat == "replay-failure-record") "F-GRM-CERTIFICATE-AS-PROOF" "certificate"
    "a failure certificate is a replay-oriented failure record, not a proof of impossibility"

@[gaimua_req "GM-GML-085"]
def readSuite (asWhat : String) : J Unit :=
  req (asWhat == "evidence-about-tested-cases") "F-GRM-TESTS-AS-THEOREM" "suite"
    "a passing suite is evidence about its cases, not an unrestricted metatheorem"

/-- The six invariants of a generated package, each checked and recorded separately. -/
structure Invariants where
  g1Closure : Bool
  g2Telescope : Bool
  g3Scope : Bool
  g4Premises : Bool
  g5Equality : Bool
  g6Status : Bool
  deriving DecidableEq, Repr

/-- A rule of a generated package, as G1–G6 need it. -/
structure GenRule where
  references : List String
  telescope : List String
  deps : List (String × List String)
  binderBoundaries : List (List String)
  premises : List String
  normalisedPremises : List String
  equivalenceObligation : Bool
  equality : Option String
  inputStatus : List Status
  status : Status
  deriving DecidableEq, Repr

def equalityStrengths : List String := ["definitional", "propositional", "judgmental", "up-to-isomorphism"]

/-- Compute the six invariants of a rule against the names the pinned package and its dependencies declare. -/
def invariants (declared : List String) (r : GenRule) : Invariants :=
  ⟨r.references.all declared.contains,
   Lexicon.telescope r.telescope r.deps && distinct r.telescope,
   r.binderBoundaries.all (· == r.binderBoundaries.headD []),
   r.normalisedPremises == r.premises || r.equivalenceObligation,
   r.equality.any equalityStrengths.contains,
   r.inputStatus.all fun s => decide (r.status ≤ s)⟩

@[gaimua_req "GM-GML-141"]
def checkGenerated (declared : List String) (rules : List GenRule) : J Unit :=
  match (rules.zipIdx).find? fun (r, _) => invariants declared r != ⟨true, true, true, true, true, true⟩ with
  | some (r, i) =>
    let v := invariants declared r
    let failed := [("G1", v.g1Closure), ("G2", v.g2Telescope), ("G3", v.g3Scope), ("G4", v.g4Premises),
      ("G5", v.g5Equality), ("G6", v.g6Status)].filter (!·.2) |>.map (·.1)
    refuse "F-GRM-STAGES-CONFLATED" s!"rule {i}" s!"the generated package fails {failed}; it is not returned"
  | none => .ok ()

/-- Every rule of an accepted generated package satisfies the six invariants G1–G6. -/
@[gaimua_req "GM-GML-141"]
theorem checkGenerated_sound (d : List String) (rs : List GenRule) (h : checkGenerated d rs = .ok ()) :
    ∀ r ∈ rs, invariants d r = ⟨true, true, true, true, true, true⟩ := by
  unfold checkGenerated at h
  split at h
  · simp [refuse] at h
  · rename_i hn
    intro r hr
    obtain ⟨i, hi⟩ : ∃ i, (r, i) ∈ rs.zipIdx := by
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hr
      exact ⟨i, List.mem_zipIdx_iff_getElem?.mpr (by simp [← he, List.getElem?_eq_getElem hi])⟩
    have := List.find?_eq_none.mp hn (r, i) hi
    simpa using this

/-! ## §50.8–§50.10 Interpretation and coherence -/

@[gaimua_req "GM-GML-086"]
def interpretationWorld (pinned : String) : J Unit :=
  req (!pinned.isEmpty && pinned != "ambient") "F-GRM-WORLD-AMBIENT" "world"
    "an interpretation pins its world in the artifact"

def satisfactionConditions : List String :=
  ["world-pinned", "declarations-covered", "environment-typed", "denotations-exist", "logical-form-supported",
   "side-conditions-met"]

@[gaimua_req "GM-GML-087"]
def satisfaction (holding : List String) (asLabel : Bool) : J Unit := do
  req (!asLabel) "F-GRM-SATISFACTION-UNCONDITIONED" "satisfaction" "satisfaction is a relation, not an approval label"
  req (satisfactionConditions.all holding.contains) "F-GRM-SATISFACTION-UNCONDITIONED" "conditions"
    s!"satisfaction needs {satisfactionConditions.filter (!holding.contains ·)}"

@[gaimua_req "GM-GML-087"]
theorem satisfaction_sound (hs : List String) (l : Bool) (h : satisfaction hs l = .ok ()) :
    ∀ c ∈ satisfactionConditions, c ∈ hs := by
  unfold satisfaction at h
  have := req_ok (req_bind_ok h).2
  intro c hc
  exact List.contains_iff_mem.mp (List.all_eq_true.mp this c hc)

@[gaimua_req "GM-GML-088"]
def recordGap (kind establishes : String) : J Unit :=
  req (kind == "obligation" && !establishes.isEmpty) "F-GRM-GAP-AS-REMARK" "gap"
    "a gap is a residual obligation naming what must be established, not a remark"

def coherenceRelations : List String := ["equality", "specified-isomorphism", "equivalence", "homotopy"]

@[gaimua_req "GM-GML-089" "GM-GML-090"]
def coherence (relation : String) (isomorphism : String) (reportedStrict : Bool) : J Unit := do
  req (coherenceRelations.contains relation) "F-GRM-AGREEMENT-UNNAMED" "relation" "a coherence claim names its relation"
  req (relation != "specified-isomorphism" || (!isomorphism.isEmpty && !reportedStrict)) "F-GRM-ISO-SUPPRESSED"
    "isomorphism" "a diagram commuting up to a specified isomorphism carries it and is not strictly commuting"

@[gaimua_req "GM-GML-091"]
def unresolvedCoherence (blocksAssembly invalidatesFragments : Bool) : J Unit :=
  req (blocksAssembly && !invalidatesFragments) "F-GRM-FRAGMENTS-INVALIDATED" "coherence"
    "unresolved coherence blocks the assembly it obstructs and leaves the fragment interpretations"

@[gaimua_req "GM-GML-092"]
def changeArtifact (admitted : Bool) (inPlace : Bool) (predecessor : String) : J Unit :=
  req (!admitted || (!inPlace && !predecessor.isEmpty)) "F-GRM-ARTIFACT-MUTATED" "artifact"
    "an admitted interpretation is immutable; a change is a successor linked to it"

@[gaimua_req "GM-GML-093"]
def checkContract (relyOn mustNotInfer : List String) (fidelity : List (String × String)) : J Unit := do
  req (!relyOn.isEmpty && !mustNotInfer.isEmpty) "F-GRM-FIDELITY-SCALAR" "contract"
    "the contract names what may be relied on and what may not be inferred"
  req (fidelity.length ≥ 2 && fidelity.all fun (d, v) => !d.isEmpty && !v.isEmpty) "F-GRM-FIDELITY-SCALAR" "fidelity"
    "fidelity is reported by declared dimension, not as a single verdict"

namespace Example

/-- §50.14: `bind x : A. f(x, y)` with `y : A` in context, under three package versions. -/
def binder : ConSig := ⟨"lam", [(["A"], "A")], "A"⟩
def fcon : ConSig := ⟨"f", [([], "A"), ([], "A")], "A"⟩
def v1 : Package := ⟨"v1", [binder, fcon], true, true⟩
def v2 : Package := { v1 with version := "v2", shadowing := false }
def v3 : Package := { v1 with version := "v3", constructors := [⟨"lam", [(["B"], "A")], "A"⟩, fcon] }

/-- The expression `lam x:A. f(x, y)` in a context holding `x` and `y` (so the binder shadows `x`). -/
def e : Term := .con "lam" [([("x", "A")], .con "f" [([], .var "x"), ([], .var "y")])]
def ctx : List (String × String) := [("x", "A"), ("y", "A")]

theorem v1_formed : stage (judge v1 true ctx e) = "formed" := by decide +kernel
theorem v2_ill_scoped : (judge v2 true ctx e).scope = .refused "illegal shadowing" := by decide +kernel
theorem v3_scoped_not_formed : stage (judge v3 true ctx e) = "scoped" := by decide +kernel

end Example

end GaiMua.Language.Grammar
