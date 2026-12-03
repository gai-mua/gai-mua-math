module

public import GaiMua.Core.Formal.K0.Reduce
public import GaiMua.Core.Formal.K0.Model
public import GaiMua.Core.Formal.K0.Subst
public import GaiMua.Core.Formal.K0.Parse
public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Bytes.Sha256

/-!
# AURORA-K0: the kernel service of Chapter 71

The judgments and refusals of Chapter 71 (`[GM-FML-053]`–`[GM-FML-065]`) over the mechanised kernel of
`GaiMua.Core.Formal.K0`:

* the edition (`K0Edition`, §71.8): maximum level, receipt policy, history heads, alias table and reduction bound,
  with a digest over its canonical rendering; a judgment carries the digest and is not replayed under another
  (`[GM-FML-053]`);
* formation (`judgeFormation`, sound and complete for the declarative rules by `judgeFormation_iff`), definitional
  equality by bounded normal forms (`defEqNf`), witnessed equivalence and compression equality (`judgeWitEq`,
  `judgeCompEq`, sound by `judgeWitEq_sound`, `judgeCompEq_sound`): three judgment kinds that are never converted into
  one another (`[GM-FML-058]`);
* the refusals of §71.9, one check each;
* the obligation registry of §71.6 (`registry`): fifteen metatheory and ten model obligations, each with the evidence
  its promotion requires and the machine evidence supplied so far. No entry is discharged: §70.19 asks that a
  discharge receipt name the exact proposition, assumptions, formalisation, toolchain, source revision and an
  independent reviewer, and a machine proof supplies all but the last (`[GM-FML-063]`).
-/

@[expose] public section

namespace GaiMua.K0

open Check Identity Universe Expr

/-! ## Canonical renderings and digests -/

/-- A string as a JSON string literal. -/
def quote (s : String) : String :=
  let esc (c : Char) : String :=
    if c == '"' then "\\\"" else if c == '\\' then "\\\\"
    else if c.toNat < 32 then
      let h := String.ofList (Nat.toDigits 16 c.toNat)
      "\\u" ++ "".pushn '0' (4 - h.length) ++ h
    else c.toString
  "\"" ++ String.join (s.toList.map esc) ++ "\""

def Tok.render : Tok → String
  | .lp => "("
  | .rp => ")"
  | .sym s => s
  | .num n => toString n
  | .str s => quote s

/-- The canonical text of an expression: its concrete tokens (§70.11, fragment D2). -/
def canonicalText (e : Expr) : String := " ".intercalate ((print e).map Tok.render)

def digest (s : String) : String := Hex.encode (Sha256.hash s.toUTF8)

def Entry.render : Entry → String
  | .decl x a => s!"{quote x} : {canonicalText a}"
  | .rcpt r p => s!"{quote r} supports {canonicalText p}"

def contextDigest (Γ : Ctx) : String := digest (" , ".intercalate (Γ.map Entry.render))

def Proj.name : Proj → String
  | .worldLevel => "worldLevel"
  | .speciesWorld => "speciesWorld"
  | .manifWorld => "manifWorld"
  | .manifSpecies => "manifSpecies"
  | .transportSource => "transportSource"
  | .transportTarget => "transportTarget"
  | .historySubject => "historySubject"

def Proj.all : List Proj :=
  [.worldLevel, .speciesWorld, .manifWorld, .manifSpecies, .transportSource, .transportTarget, .historySubject]

def IExpr.render : IExpr → String
  | .base e => canonicalText e
  | .lvl i => s!"(level {i})"
  | .alias a => s!"(alias {quote a})"
  | .proj k t => s!"({k.name} {t.render})"

/-- The edition of §71.8: every derivation is relative to it. -/
structure K0Edition where
  id : String
  maxLevel : Nat
  receipts : List (Ref × Expr)
  histories : List (Ref × Expr × Expr × Ref)
  aliases : Table
  maxSteps : Nat

def K0Edition.toEdition (ed : K0Edition) : Edition :=
  ⟨ed.maxLevel, fun r p => ed.receipts.contains (r, p), fun h w s d => ed.histories.contains (h, w, s, d)⟩

def K0Edition.receiptPolicyDigest (ed : K0Edition) : String :=
  digest (" , ".intercalate (ed.receipts.map fun (r, p) => s!"{quote r} binds {canonicalText p}"))

/-- The edition digest: syntax, rules, conversion, universe policy and receipt policy (§71.1, `[GM-FML-053]`). -/
def K0Edition.digest (ed : K0Edition) : String :=
  GaiMua.K0.digest (" | ".intercalate [
    "AURORA-K0", quote ed.id,
    "sorts=Univ,World,Species,Manif,Trans,Hist,Witness,Id,CompEq",
    "terms=var,world,species,manif,transport,historyEmpty,historyExtend,witness,refl,compression",
    s!"universe=Predicative,NonCumulative,MaxLevel={ed.maxLevel}",
    "reduction=AliasUnfolding,ConstructorProjection",
    s!"aliases={" , ".intercalate (ed.aliases.map fun (a, t) => s!"{quote a} -> {t.render}")}",
    s!"max_steps={ed.maxSteps}",
    s!"histories={" , ".intercalate (ed.histories.map fun (h, w, s, d) =>
      s!"{quote h} -> {canonicalText w} {canonicalText s} {quote d}")}",
    s!"receipt_policy={ed.receiptPolicyDigest}"])

/-! ## The three judgment kinds -/

/-- Formation: the type of a term in a context, when the context is well formed. -/
def judgeFormation (E : Edition) (Γ : Ctx) (t : Expr) : Option Expr :=
  if ctxCheck E Γ then infer E Γ t else none

/-- Formation is decided exactly (K0-META-006). -/
@[gaimua_req "GM-FML-060"]
theorem judgeFormation_iff {E : Edition} {Γ : Ctx} {t a : Expr} : judgeFormation E Γ t = some a ↔ HasType E Γ t a := by
  unfold judgeFormation
  constructor
  · intro h
    split at h
    · rename_i hc; exact infer_sound ((ctxCheck_iff Γ).mp hc) _ _ h
    · cases h
  · intro h
    have hc := (ctxCheck_iff Γ).mpr (hasType_ctx h)
    simp only [hc, ↓reduceIte]
    exact infer_complete h

/-- Witnessed equivalence: both endpoints have the sort and the exact receipt is in the context. -/
def judgeWitEq (E : Edition) (Γ : Ctx) (t u a : Expr) (r : Ref) : Bool :=
  judgeFormation E Γ t == some a && judgeFormation E Γ u == some a && Γ.contains (.rcpt r (equivalent a t u))

@[gaimua_req "GM-FML-058"]
theorem judgeWitEq_sound {E : Edition} {Γ : Ctx} {t u a : Expr} {r : Ref} (h : judgeWitEq E Γ t u a r = true) :
    WitEqJ E Γ t u a r := by
  simp only [judgeWitEq, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  exact .intro (judgeFormation_iff.mp h.1.1) (judgeFormation_iff.mp h.1.2) h.2

/-- Compression equality: the authorising receipt `k` names the witnessed equivalence. -/
def judgeCompEq (E : Edition) (Γ : Ctx) (t u a : Expr) (k : Ref) : Bool :=
  match rcptOf Γ k with
  | some (compAuth a' t' u' r _ _ _) => a' == a && t' == t && u' == u && judgeWitEq E Γ t u a r
  | _ => false

@[gaimua_req "GM-FML-058"]
theorem judgeCompEq_sound {E : Edition} {Γ : Ctx} {t u a : Expr} {k : Ref} (h : judgeCompEq E Γ t u a k = true) :
    CompEqJ E Γ t u a k := by
  unfold judgeCompEq at h
  split at h
  · rename_i a' t' u' r o hx hy hk
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hw⟩ := h
    exact .intro (judgeWitEq_sound hw) (rcptOf_sound hk)
  · cases h

inductive EqKind where
  | defEq | witEq | compEq
  deriving DecidableEq, Repr

def EqKind.tag : EqKind → String
  | .defEq => "DEF_EQ"
  | .witEq => "WIT_EQV"
  | .compEq => "COMP_EQ"

def EqKind.ofTag? : String → Option EqKind
  | "DEF_EQ" => some .defEq
  | "WIT_EQV" => some .witEq
  | "COMP_EQ" => some .compEq
  | _ => none

def EqOutcome.tag : EqOutcome → String
  | .accept => "Holds"
  | .notEqual => "Fails"
  | .unknown => "Unknown"

/-! ## The refusals of §71.9 -/

/-- `[GM-FML-053]`: a judgment is replayed only under the edition it was sealed under. -/
@[gaimua_req "GM-FML-053"]
def checkEdition (sealed current : String) : J Unit :=
  req (sealed == current) "F-K0-EDITION-CROSSED" "edition_digest"
    "a judgment sealed under one edition is not rechecked or relabelled under another"

/-- `[GM-FML-054]`: a decision consults canonical identifiers only. -/
@[gaimua_req "GM-FML-054"]
def checkOpaque (consulted : List String) : J Unit :=
  req (consulted.all (· == "canonical_identifier")) "F-K0-PAYLOAD-OPENED" "consulted"
    "law-bundle, predicate, data, receipt and event references are compared as identifiers and never opened"

/-- `[GM-FML-055]`: two manifestations are identified only when their syntax, history reference included, agrees. -/
@[gaimua_req "GM-FML-055"]
def checkIdentify (m₁ m₂ : Expr) : J Unit :=
  req (m₁ == m₂) "F-K0-HISTORY-ERASED" "identify"
    "manifestations that differ in any reference, the history reference included, remain distinct"

/-- The history reference is part of the syntax. -/
@[gaimua_req "GM-FML-055"]
theorem history_distinct {w s : Expr} {d r h h' : Ref} (hne : h ≠ h') : manif w s d r h ≠ manif w s d r h' := by
  intro e; cases e; exact hne rfl

/-- `[GM-FML-056]`: a compression or reflexivity term is an inhabitant only when its formation succeeds. -/
@[gaimua_req "GM-FML-056"]
def checkInhabitant (E : Edition) (Γ : Ctx) (t a : Expr) : J Unit :=
  req (judgeFormation E Γ t == some a) "F-K0-ENDPOINT-REWRITTEN" "term"
    "a reflexivity or compression term is an inhabitant candidate until its side condition binds, and neither rewrites its endpoints"

/-- `[GM-FML-057]`: no coercion between universe levels. -/
@[gaimua_req "GM-FML-057"]
def checkCoercion (src tgt : Nat) : J Unit :=
  req (src == tgt) "F-K0-CUMULATIVITY" "level" "the universe policy is non-cumulative; no coercion between levels exists"

/-- `[GM-FML-058]`: a result is reported at the judgment kind that established it. -/
@[gaimua_req "GM-FML-058"]
def checkReport (established reported : EqKind) : J Unit :=
  req (established == reported) "F-K0-EQUALITY-CONVERTED" "kind"
    "definitional equality, witnessed equivalence and compression equality are distinct judgments"

/-- The eight registered reduction rules. -/
def registeredReductions : List String := "aliasUnfolding" :: Proj.all.map Proj.name

/-- `[GM-FML-059]`: only registered reductions. -/
@[gaimua_req "GM-FML-059"]
def checkReductions (rs : List String) : J Unit :=
  req (rs.all registeredReductions.contains) "F-K0-REDUCTION-ADDED" "reductions"
    "definitional equality uses registered alias unfolding and constructor projections only; no beta, eta, iota, recursive or proof-irrelevance reduction"

/-- `[GM-FML-059]`: weakening only by an explicit right extension. -/
@[gaimua_req "GM-FML-059"]
def checkWeakening (explicitExtension : Bool) : J Unit :=
  req explicitExtension "F-K0-IMPLICIT-WEAKENING" "extension" "no implicit weakening; name the right extension"

/-- `[GM-FML-060]`: an exhausted bound is reported as unknown. -/
@[gaimua_req "GM-FML-060"]
def checkBoundReport (outcome : EqOutcome) (reported : String) : J Unit :=
  req (outcome != .unknown || reported == "Unknown") "F-K0-BOUND-AS-NEGATIVE" "outcome"
    "bound exhaustion, an alias cycle or a stuck projection yields unknown, never inequality"

/-- The eleven expressly unsupported operations (§71.4). -/
def unsupportedOps : List String :=
  ["theorem_proving", "higher_order_unification", "proof_search", "implicit_elaboration", "arbitrary_equality_reasoning",
   "semantic_transport_validation", "model_existence", "descent_effectivity", "reconstruction_uniqueness",
   "open_problem_resolution", "cross_edition_conversion"]

/-- The seven decidable fragments the kernel offers. -/
def fragments : List String :=
  ["lexical_admissibility", "unique_parsing", "context_formation", "formation_checking", "definitional_equality",
   "equivalence_and_compression_formation", "trace_replay"]

/-- `[GM-FML-061]`. -/
@[gaimua_req "GM-FML-061"]
def checkCapability (op : String) : J Unit := do
  req (!unsupportedOps.contains op) "F-K0-UNSUPPORTED-OFFERED" "operation" s!"{op} is expressly unsupported by the kernel"
  req (fragments.contains op) "F-K0-UNSUPPORTED-OFFERED" "operation" s!"the kernel offers only {fragments}"

/-- `[GM-FML-062]`: names resolve in the explicit context; nothing is inserted. -/
@[gaimua_req "GM-FML-062"]
def checkResolution (Γ : Ctx) (name source : String) (inserted : Bool) : J Unit := do
  req (!inserted) "F-K0-IMPLICIT-INSERTED" "implicit" "the frontend inserts no implicit argument"
  req (source == "context" && Γ.declared.contains name) "F-K0-IMPLICIT-INSERTED" "source"
    "names resolve in the explicit local context, never in an ambient registry"

/-- `[GM-FML-064]`: a finite-model receipt concerns that structure and that checker version. -/
@[gaimua_req "GM-FML-064"]
def checkModelReading (reading : String) : J Unit :=
  req (reading == "structure_and_checker") "F-K0-MODEL-GENERALISED" "reading"
    "a finite-model receipt concerns that structure and that checker version, not consistency, adequacy or conservativity"

/-! ## The obligation registry (§71.6, §71.8) -/

inductive OblKind where
  | metatheory | model
  deriving DecidableEq, Repr

structure Obligation where
  id : String
  target : String
  kind : OblKind
  required : List String
  /-- Evidence supplied so far: (evidence kind, pointer). -/
  supplied : List (String × String)
  note : String

/-- What a discharge receipt must identify besides the evidence (§70.19). -/
def receiptFields : List String :=
  ["proposition", "assumptions", "formalisation", "toolchain", "source_revision", "independent_reviewer"]

def Obligation.status (_ : Obligation) : String := "Open"

def metaObl (n target : String) (req : List String) (sup : List (String × String)) (note : String := "") : Obligation :=
  ⟨s!"K0-META-{n}", target, .metatheory, req, sup, note⟩

def modObl (n target : String) (req : List String) (sup : List (String × String)) (note : String := "") : Obligation :=
  ⟨s!"K0-MOD-{n}", target, .model, req, sup, note⟩

def registry : List Obligation := [
  metaObl "001" "concrete grammar has unique parsing after canonical Unicode normalization"
    ["mechanised_grammar", "parser_specification", "ambiguity_search", "independent_proof"]
    [("mechanised_grammar", "GaiMua.K0.print"), ("parser_specification", "GaiMua.K0.parse"),
     ("ambiguity_search", "GaiMua.K0.parse_print"), ("independent_proof", "GaiMua.K0.parse_unique")]
    "proved at the token level; the Unicode normalisation to tokens is the lexical layer's",
  metaObl "002" "context lookup and extension are deterministic" ["formal_definitions", "exact_proof"]
    [("formal_definitions", "GaiMua.K0.CtxOk"), ("exact_proof", "GaiMua.K0.lookup_unique")],
  metaObl "003" "substitution preserves K0 typing" ["rule_by_rule_proof"]
    [("counterexample", "GaiMua.K0.meta003_refuted"), ("rule_by_rule_proof", "GaiMua.K0.subst_last")]
    "false as stated under exact receipt binding; proved for substitution of the last declaration",
  metaObl "004" "registered reduction preserves typing" ["formal_proof_aliases_and_projections"]
    [("formal_proof_aliases_and_projections", "GaiMua.K0.subject_reduction")],
  metaObl "005" "bounded normalization procedure terminates on admitted alias tables"
    ["formal_argument", "checker_correspondence"]
    [("formal_argument", "GaiMua.K0.normalize_terminates"), ("checker_correspondence", "GaiMua.K0.normalize_sound"),
     ("normalization_of_the_calculus", "GaiMua.K0.strongly_normalizing")],
  metaObl "006" "algorithmic checking agrees with declarative K0 rules" ["mechanised_correspondence"]
    [("mechanised_correspondence", "GaiMua.K0.judgeFormation_iff")],
  metaObl "007" "definitional equality procedure is decidable for the declared finite fragment"
    ["exact_algorithm", "termination_proof", "correctness_proof"]
    [("exact_algorithm", "GaiMua.K0.defEqNf"), ("termination_proof", "GaiMua.K0.normalize_terminates"),
     ("correctness_proof", "GaiMua.K0.notEqual_sound")],
  metaObl "008" "universe indices are coherent and do not admit accidental cumulativity"
    ["universe_model_or_relative_interpretation"]
    [("non_cumulativity", "GaiMua.K0.world_level_unique")]
    "no term has two levels; no universe model is supplied",
  metaObl "009" "equality variants remain non-collapsing under serialization, substitution, replay, and API transport"
    ["formal_invariant", "adversarial_receipts"]
    [("formal_invariant", "GaiMua.K0.noncollapse")],
  metaObl "010" "at least one nontrivial model validates the rules" ["model_construction", "independent_validation"]
    [("model_construction", "GaiMua.K0.sound")],
  metaObl "011" "relative consistency, if pursued" ["relative_consistency_metatheorem"]
    [("receipt_relative_consistency", "GaiMua.K0.no_false_witness")]
    "consistency relative to a named base theory holds trivially (k0_consistent); K0 derives nothing beyond its receipts",
  metaObl "012" "conservativity over any source theory" ["interpretation", "conservativity_proof"] []
    "stated as GaiMua.K0.Conservative; not claimed",
  metaObl "013" "independent replay corresponds to the same canonical judgment"
    ["serialisation_specification", "cross_implementation_evidence"]
    [("serialisation_specification", "GaiMua.K0.print_injective")],
  metaObl "014" "receipt substitution cannot transplant authority" ["scope_discipline", "negative_fixtures"]
    [("scope_discipline", "GaiMua.K0.no_transplant_subst"), ("negative_fixtures", "GaiMua.K0.meta003_refuted")],
  metaObl "015" "resource bounds do not change accepted judgments inside a declared supported envelope"
    ["bound_adequacy_statement", "evidence"] [("bound_adequacy_statement", "GaiMua.K0.defEqNf_mono")],
  modObl "001" "carrier nonemptiness" ["finite_interpretation"]
    [("finite_interpretation", "GaiMua.K0.Example.world_inhabited")],
  modObl "002" "dependency well-definedness" ["family_interpretation"] [("family_interpretation", "GaiMua.K0.sem")],
  modObl "003" "receipt adequacy" ["atom_evidence"] [("atom_evidence", "GaiMua.K0.holds")],
  modObl "004" "equality separation" ["separated_relations"] [("separated_relations", "GaiMua.K0.Example.id_empty")],
  modObl "005" "history sensitivity" ["distinct_heads"] [("distinct_heads", "GaiMua.K0.Example.histories_distinct")],
  modObl "006" "compression interface" ["interface_interpretation"] []
    "the toy structure interprets compression by its authorisation table without a named observation interface",
  modObl "007" "transport meaning" ["carrier_and_preservation"] []
    "the toy structure gives no preservation property (GaiMua.K0.Example.transport_unrelated)",
  modObl "008" "rule validation" ["rule_validation"] [("rule_validation", "GaiMua.K0.sound")],
  modObl "009" "counterexample search" ["preserved_failures"]
    [("preserved_failures", "GaiMua.K0.Example.transport_unrelated")],
  modObl "010" "model-existence scope" ["scope_statement"] [("scope_statement", "GaiMua.K0.Example.M0")]
    "one supplied finite structure; no theorem that models exist generally"]

def registryIds : List String := registry.map (·.id)

/-- `[GM-FML-063]`: a discharge needs every required evidence kind and a complete receipt, independent reviewer
included. -/
@[gaimua_req "GM-FML-063"]
def checkDischarge (id : String) (evidence receipt : List String) : J Unit :=
  match registry.find? (·.id == id) with
  | none => refuse "F-K0-OBLIGATION-CLOSED" "obligation" s!"{id} is not in the registry"
  | some o => do
    req (o.required.all evidence.contains) "F-K0-OBLIGATION-CLOSED" "evidence"
      s!"{id} requires {o.required} before its status can change"
    req (receiptFields.all receipt.contains) "F-K0-OBLIGATION-CLOSED" "receipt"
      s!"a discharge receipt identifies {receiptFields}"

/-- A discharge request that passes names every required evidence kind and every receipt field. -/
theorem checkDischarge_sound {id : String} {ev rc : List String} (h : checkDischarge id ev rc = .ok ()) :
    ∃ o ∈ registry, o.id = id ∧ (∀ k ∈ o.required, k ∈ ev) ∧ ∀ f ∈ receiptFields, f ∈ rc := by
  unfold checkDischarge at h
  split at h
  · cases h
  · rename_i o ho
    obtain ⟨h1, h2⟩ := req_bind_ok h
    have h1 := List.all_eq_true.mp h1
    have h2 := List.all_eq_true.mp (req_ok h2)
    refine ⟨o, List.mem_of_find?_eq_some ho, by simpa using List.find?_some ho, fun k hk => ?_, fun f hf => ?_⟩
    · simpa using h1 k hk
    · simpa using h2 f hf

/-- `[GM-FML-065]`: the list is published whole. -/
@[gaimua_req "GM-FML-065"]
def checkPublished (ids : List String) : J Unit :=
  req (registryIds.all ids.contains) "F-K0-LIST-SUMMARISED" "statements"
    "the owned statements are published as a list, each with its type, status, grade and promotion requirement"

end GaiMua.K0
