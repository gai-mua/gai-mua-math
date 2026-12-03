module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Bytes.Unicode

/-!
# Chapter 48: structure motifs and the lexicon

* **Motifs are questions** (`[GM-GML-022]`–`[GM-GML-031]`). A motif is a source-bound research proposal with its
  occurrences, declared differences, uncertainty, scope (with biases and exclusions) and a non-empty set of negative
  examples (`checkMotif_sound`). An occurrence keeps its four layers apart; a world hint is a clue; a statistic orders
  inspection and decides nothing; a research edge is investigatory; a normalisation keeps its path to the source,
  and a lossy one is inadmissible until repaired or bounded; a grouping is a neighbourhood, never a class.
* **Primitives** (`[GM-GML-032]`–`[GM-GML-036]`, `[GM-GML-040]`, `[GM-GML-047]`). Plural fields stay plural until the
  evidence singularises them; a signature is a telescope of parameters, explicit and implicit inputs, and
  suppression does not reduce arity; an opaque sort is used only with its obligations; translation is not equality;
  variance is declared per position from the six modes of [S01, Vol. III, §42.6, p. 8848]; an unresolved denotation
  keeps its unresolved anchor; a formation proposal is not an inference rule.
* **Identity and surface** (`[GM-GML-037]`–`[GM-GML-039]`, `[GM-GML-044]`–`[GM-GML-046]`). A symbol is its activated
  declaration; equivalent presentations merge nothing; a change of meaning under a glyph is a new version; the
  original bytes are kept and a lost typographic distinction leaves a partially recovered form; a successor deletes
  no open reading without a resolution record; renderings with one normal form get one judgment.
* **Collision and migration** (`[GM-GML-041]`–`[GM-GML-043]`, `[GM-GML-142]`). Resolution uses the full binding key;
  migration declares one of the eight transitions per primitive, a merge with agreement evidence, a split with its
  dependency analysis; an overload is declared, never inferred; a primitive reaches anchoring only with its collision
  judgments, and two byte-distinct forms with one confusable skeleton are never one form (`confusable_distinct`).
  The skeleton table here is a pinned subset (Cyrillic and Greek letters confusable with Latin ones).
-/

@[expose] public section

namespace GaiMua.Language.Lexicon

open Check Identity Universe

/-! ## §48.1–§48.4 Motifs -/

/-- `StructureMotifCandidate` (§48.9), as the checks need it. -/
structure Motif where
  occurrences : List String
  differences : Option (List String)
  uncertainty : Option String
  scope : String
  biases : Option (List String)
  negatives : List String
  sourceBindings : List String
  recordedAs : String
  deriving DecidableEq, Repr

@[gaimua_req "GM-GML-022" "GM-GML-024" "GM-GML-028" "GM-GML-031"]
def checkMotif (m : Motif) : J Unit := do
  req (m.recordedAs == "research-proposal") "F-MOT-TOKEN-SEQUENCE" "recorded_as"
    "a motif is a research proposal, not an assertion that its fragments share a structure"
  req (!m.occurrences.isEmpty && !m.sourceBindings.isEmpty) "F-MOT-TOKEN-SEQUENCE" "support_occurrence_refs"
    "a motif is bound to its occurrences in the corpus"
  req (m.differences.isSome && m.uncertainty.any (!·.isEmpty)) "F-MOT-DIFFERENCES-DROPPED" "differences"
    "declared differences and uncertainty are constitutive"
  req (!m.scope.isEmpty && m.biases.isSome) "F-MOT-SCOPE-EXCEEDED" "scope" "a motif declares its corpus scope with its biases"
  req (!m.negatives.isEmpty) "F-MOT-NO-COUNTEREXAMPLES" "counterinstance_set_ref"
    "a proposal that states nothing counting against it is insufficiently discriminating"

@[gaimua_req "GM-GML-022" "GM-GML-031"]
theorem checkMotif_sound (m : Motif) (h : checkMotif m = .ok ()) :
    m.recordedAs = "research-proposal" ∧ m.negatives ≠ [] ∧ m.differences.isSome ∧ m.occurrences ≠ [] := by
  unfold checkMotif at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  obtain ⟨h3, h⟩ := req_bind_ok h
  obtain ⟨_, h⟩ := req_bind_ok h
  have h5 := req_ok h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff] at h2 h3
  exact ⟨by simpa using h1, by simpa using h5, h3.1, h2.1⟩

/-- The four layers of an occurrence; none is inferred from another. -/
inductive Layer where
  | surfaceForm | grammaticalRole | structuralRole | typedInterpretation
  deriving DecidableEq, Repr

def Layer.ofTag? : String → Option Layer
  | "surface-form" => some .surfaceForm | "grammatical-role" => some .grammaticalRole
  | "structural-role" => some .structuralRole | "typed-interpretation" => some .typedInterpretation | _ => none

@[gaimua_req "GM-GML-023"]
def inferLayer (target source : Layer) : J Unit :=
  req (target == source) "F-MOT-LAYER-COLLAPSED" "layer" "the four layers of an occurrence are recorded separately"

@[gaimua_req "GM-GML-025"]
def useWorldHint (asWhat : String) : J Unit :=
  req (asWhat == "clue") "F-MOT-HINT-AS-ASSIGNMENT" "world_hints" "a world hint is a clue, never a world assignment"

/-- A statistic may order inspection; admissibility, denotation, canonicity and equivalence are never its function. -/
@[gaimua_req "GM-GML-026"]
def fromStatistic (use : String) : J Unit :=
  req (use == "order-inspection" || use == "descriptive-metadata") "F-MOT-FREQUENCY-ADMITS" "statistic"
    s!"{use} is not derived from a frequency, centrality, agreement or confidence statistic"

@[gaimua_req "GM-GML-027"]
def consumeEdge (kind asWhat : String) : J Unit :=
  req (kind != "research" || asWhat == "investigatory") "F-MOT-EDGE-AS-DEPENDENCY" "edge"
    "a research edge is investigatory and is not consumed as a dependency"

/-- A conclusion stays within the declared corpus scope. -/
@[gaimua_req "GM-GML-028"]
def concludeWithin (scope claimScope : String) : J Unit :=
  req (scope == claimScope) "F-MOT-SCOPE-EXCEEDED" "scope" s!"a conclusion about {claimScope} exceeds the scope {scope}"

/-- The information a normalisation must not lose. -/
def protectedInfo : List String := ["binding", "variance", "hypothesis", "world"]

/-- A normalised fragment is admissible for lexical construction when it keeps its path to the source and has lost
none of the protected information, or has its loss repaired or bounded. -/
@[gaimua_req "GM-GML-029"]
def admitFragment (sourcePath : String) (lost : List String) (repairedOrBounded : Bool) : J Unit := do
  req (!sourcePath.isEmpty) "F-MOT-NORMALIZATION-LOSSY" "normalized" "a normalisation keeps a path back to the source"
  req (!lost.any protectedInfo.contains || repairedOrBounded) "F-MOT-NORMALIZATION-LOSSY" "normalized"
    s!"the fragment lost {lost.filter protectedInfo.contains}: inadmissible until repaired or bounded"

@[gaimua_req "GM-GML-030"]
def useGrouping (profile asWhat : String) : J Unit := do
  req (!profile.isEmpty) "F-MOT-NEIGHBOURHOOD-AS-CLASS" "comparison_profile" "a grouping declares its comparison profile"
  req (asWhat == "research-neighbourhood") "F-MOT-NEIGHBOURHOOD-AS-CLASS" "grouping"
    "a grouping is a research neighbourhood, never an equivalence class"

/-! ## §48.5 Primitives -/

/-- A field the evidence leaves plural stays plural. -/
@[gaimua_req "GM-GML-032"]
def singularise (evidenceValues recorded : Nat) : J Unit :=
  req (recorded ≥ evidenceValues || evidenceValues ≤ 1) "F-MOT-PREMATURE-SINGULAR" "interpretation_set"
    "a plural field is not singularised beyond the evidence"

/-- A typed signature: parameters, explicit inputs and implicit inputs, as a telescope (each entry may depend on the
earlier ones only). -/
structure Signature where
  params : List String
  explicit : List String
  implicit : List String
  deps : List (String × List String)
  deriving DecidableEq, Repr

def Signature.entries (s : Signature) : List String := s.params ++ s.implicit ++ s.explicit

/-- Each entry depends only on entries declared before it. -/
def telescopeAux (deps : List (String × List String)) : List String → List String → Bool
  | _, [] => true
  | seen, x :: xs => ((deps.lookup x).getD []).all seen.contains && telescopeAux deps (x :: seen) xs

def telescope (entries : List String) (deps : List (String × List String)) : Bool := telescopeAux deps [] entries

/-- A signature is a telescope, and its semantic arity counts every input, implicit ones included. -/
@[gaimua_req "GM-GML-033"]
def checkSignature (s : Signature) (claimedArity : Nat) (dependsOnBase : Bool) : J Unit := do
  req (telescope s.entries s.deps && distinct s.entries) "F-MOT-ARITY-SUPPRESSED" "signature"
    "dependency is a telescope: an entry depends only on earlier ones"
  req (claimedArity == s.explicit.length + s.implicit.length) "F-MOT-ARITY-SUPPRESSED" "arity"
    "notational suppression does not reduce semantic arity"
  req (!dependsOnBase || !(s.implicit ++ s.params).isEmpty) "F-MOT-ARITY-SUPPRESSED" "implicit"
    "a construction depending on a base records the base as an implicit input"

/-- An opaque sort is used only with its unresolved obligations; its equality, constructors, eliminators and transport
are unknown. -/
@[gaimua_req "GM-GML-034"]
def useSort (isOpaque : Bool) (use : String) : J Unit :=
  req (!isOpaque || use == "mention") "F-MOT-OPAQUE-USED" "sort"
    s!"an opaque sort is not used for {use}: its behaviour is not known"

def sortRelations : List String := ["equality", "subtyping", "coercion", "equivalence", "translation"]

/-- A relation of a weaker kind is not consumed where a stronger one is required. -/
@[gaimua_req "GM-GML-035"]
def consumeRelation (have_ required : String) : J Unit := do
  req (sortRelations.contains have_) "F-MOT-TRANSLATION-AS-EQUALITY" "relation" s!"{have_} is not a declared sort relation"
  req (have_ == required || have_ == "equality") "F-MOT-TRANSLATION-AS-EQUALITY" "relation"
    s!"a {have_} is not consumed where {required} is required"

/-- The six variance modes ([S01, Vol. III, §42.6, p. 8848]). -/
def varianceModes : List String := ["covariant", "contravariant", "invariant", "mixed", "dependent", "unknown"]

@[gaimua_req "GM-GML-036"]
def checkVariance (positions : Nat) (declared : List String) (inferredFromOrder : Bool) : J Unit := do
  req (!inferredFromOrder) "F-MOT-VARIANCE-INFERRED" "variance_profile" "variance is not inferred from argument order"
  req (declared.length == positions && declared.all varianceModes.contains) "F-MOT-VARIANCE-INFERRED" "variance_profile"
    "every argument position declares one of the six modes, unknown included"

@[gaimua_req "GM-GML-036"]
theorem checkVariance_sound (n : Nat) (d : List String) (i : Bool) (h : checkVariance n d i = .ok ()) :
    i = false ∧ d.length = n ∧ ∀ m ∈ d, m ∈ varianceModes := by
  unfold checkVariance at h
  obtain ⟨h1, h2⟩ := req_bind_ok h
  have := req_ok h2
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at this
  exact ⟨by simpa using h1, this.1, this.2⟩

/-- An unresolved denotation keeps its unresolved anchor; no placeholder and no constructed universal object. -/
@[gaimua_req "GM-GML-040"]
def anchorOf (established : Bool) (anchor : String) : J Unit :=
  req (established || anchor == "unresolved") "F-MOT-PLACEHOLDER-ANCHOR" "anchor"
    s!"an unresolved denotation is not filled with {anchor}"

@[gaimua_req "GM-GML-047"]
def asInferenceRule (kind justification : String) : J Unit :=
  req (kind == "inference-rule" && !justification.isEmpty) "F-MOT-RULE-SMUGGLED" "rule"
    "a lexical formation proposal is not an inference rule; an inference rule carries its own justification"

/-! ## §48.6 Identity and surface -/

/-- Two primitives are one only by their activated semantic declaration (family, version, declaration digest). -/
@[gaimua_req "GM-GML-037"]
def merge (declA declB : String) (basis : String) : J Unit :=
  req (basis == "same-declaration" && declA == declB) "F-MOT-PRESENTATION-MERGE" "merge"
    "equivalent presentations do not merge two primitives"

structure Meaning where
  glyph : String
  denotation : String
  binder : String
  variance : String
  world : String
  version : Nat
  deriving DecidableEq, Repr

/-- A change of denotation, binder, variance or world binding is a new semantic version. -/
@[gaimua_req "GM-GML-038" "GM-GML-045"]
def update (old new : Meaning) : J Unit :=
  req ((old.denotation == new.denotation && old.binder == new.binder && old.variance == new.variance &&
      old.world == new.world) || new.version > old.version) "F-MOT-SILENT-RESEMANTICISE" "version"
    "a meaning-bearing change under an unchanged glyph or identifier requires a successor"

/-- An update that keeps the version keeps the denotation, the binder, the variance and the world. -/
@[gaimua_req "GM-GML-038" "GM-GML-045"]
theorem update_sound (o n : Meaning) (h : update o n = .ok ()) (hv : n.version ≤ o.version) :
    n.denotation = o.denotation ∧ n.binder = o.binder ∧ n.variance = o.variance ∧ n.world = o.world := by
  have := req_ok h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with ⟨⟨⟨a, b⟩, c⟩, d⟩ | hlt
  · exact ⟨a.symm, b.symm, c.symm, d.symm⟩
  · omega

/-- Canonicalisation keeps the original bytes; a fragment whose source-significant distinction was erased is a
partially recovered form, not a primitive. -/
@[gaimua_req "GM-GML-039"]
def canonicalise (original normalised : String) (distinctionLost : Bool) (asPrimitive : Bool) : J String := do
  req (!original.isEmpty) "F-MOT-TYPOGRAPHY-ERASED" "original" "the original bytes are kept beside the normalised form"
  if distinctionLost then
    req (!asPrimitive) "F-MOT-TYPOGRAPHY-ERASED" "primitive"
      "a source-significant distinction was lost: the result is a partially recovered surface form"
    .ok "partially-recovered"
  else .ok (if normalised == Unicode.nfc original then "canonical" else "partially-recovered")

/-- A successor deletes an open item only with a resolution record naming its premises. -/
@[gaimua_req "GM-GML-044"]
def successorLexeme (old new resolved : List String) : J Unit :=
  req (old.all fun x => new.contains x || resolved.contains x) "F-MOT-DENOTATION-DELETED" "successor"
    "an unresolved denotation, assumption, bound, competing reading or prohibited meaning is not deleted silently"

/-- Renderings with one normal form receive one syntax judgment; different normal forms are different notations. -/
@[gaimua_req "GM-GML-046"]
def judgeRenderings (nfA nfB judgmentA judgmentB : String) : J Unit :=
  req (nfA != nfB || judgmentA == judgmentB) "F-MOT-RENDERING-DIVERGENT" "judgment"
    "two renderings with one candidate syntax tree receive identical syntax-level judgments"

/-! ## §48.7 Collision, shadowing, migration -/

/-- The full binding key: language family, language version, namespace path, world reference. -/
@[gaimua_req "GM-GML-041"]
def resolve (family version ns world : String) : J Unit :=
  req ([family, version, ns, world].all (!·.isEmpty) && version != "*" && version != "latest")
    "F-MOT-KEY-INCOMPLETE" "binding_key" "an occurrence resolves against the full versioned binding key"

def transitions : List String :=
  ["unchanged", "presentation-renamed", "semantically-narrowed", "semantically-broadened", "split", "merged",
   "deprecated", "unresolved"]

@[gaimua_req "GM-GML-042"]
def migrate (transition evidence : String) (ambiguousText : Bool) (boundTo : String) : J Unit := do
  req (transitions.contains transition) "F-MOT-MIGRATION-UNTYPED" "transition" "a migration declares one of the eight transitions"
  req (transition != "merged" || evidence.startsWith "agreement:") "F-MOT-MIGRATION-UNTYPED" "evidence"
    "a merge carries evidence of agreement at the claimed strength"
  req (transition != "split" || evidence.startsWith "dependency-analysis:") "F-MOT-MIGRATION-UNTYPED" "evidence"
    "a split carries its dependency analysis"
  req (!ambiguousText || boundTo == "old-version") "F-MOT-MIGRATION-UNTYPED" "binding"
    "text that cannot be disambiguated stays bound to the old version"

/-- An overload relation is declared by the language version, never inferred from elaboration. -/
@[gaimua_req "GM-GML-043"]
def overload (declaredByVersion : Bool) (deterministic : Bool) : J Unit :=
  req (declaredByVersion && deterministic) "F-MOT-OVERLOAD-INFERRED" "overload"
    "an overload is declared with deterministic qualification; successful elaboration invents none"

/-- The skeleton of a code point under the pinned confusable subset: Cyrillic and Greek letters to the Latin letter
they are confusable with. -/
def skeletonChar (c : Char) : Char :=
  match ([('а', 'a'), ('е', 'e'), ('о', 'o'), ('р', 'p'), ('с', 'c'), ('у', 'y'), ('х', 'x'), ('і', 'i'), ('ј', 'j'),
    ('ѕ', 's'), ('А', 'A'), ('В', 'B'), ('Е', 'E'), ('К', 'K'), ('М', 'M'), ('Н', 'H'), ('О', 'O'), ('Р', 'P'),
    ('С', 'C'), ('Т', 'T'), ('Х', 'X'), ('ο', 'o'), ('ν', 'v'), ('Α', 'A'), ('Β', 'B'), ('Ε', 'E'), ('Ζ', 'Z'),
    ('Η', 'H'), ('Ι', 'I'), ('Κ', 'K'), ('Μ', 'M'), ('Ν', 'N'), ('Ο', 'O'), ('Ρ', 'P'), ('Τ', 'T'), ('Υ', 'Y'),
    ('Χ', 'X')] : List (Char × Char)).lookup c with
  | some l => l
  | none => c

def skeleton (s : String) : List Char := (Unicode.nfc s).toList.map skeletonChar

/-- A candidate reaches anchoring only with its collision judgments; a form confusable with an existing one is a
collision, resolved only by qualification or a declared policy. -/
@[gaimua_req "GM-GML-142"]
def admitForm (form : String) (existing : List String) (collisionChecked : Bool) (resolution : String) : J Unit := do
  req collisionChecked "F-MOT-COLLISION-UNCHECKED" "collision_set"
    "a primitive reaches anchoring only after its collision and confusable checks"
  let collides := existing.filter fun e => e != form && skeleton e == skeleton form
  req (collides.isEmpty || resolution == "qualification" || resolution.startsWith "policy:") "F-MOT-COLLISION-UNCHECKED"
    "collision_set" s!"{form} is confusable with {collides}; a collision is resolved by qualification or a declared policy"

/-- Two byte-distinct forms with one skeleton are recorded as a collision, never as one form. -/
@[gaimua_req "GM-GML-142"]
theorem confusable_distinct (f e : String) (ex : List String) (c : Bool) (r : String) (he : e ∈ ex) (hne : e ≠ f)
    (hs : skeleton e = skeleton f) (h : admitForm f ex c r = .ok ()) :
    c = true ∧ (r = "qualification" ∨ r.startsWith "policy:" = true) := by
  unfold admitForm at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  have h2 := req_ok h
  refine ⟨h1, ?_⟩
  have hmem : e ∈ ex.filter (fun x => x != f && skeleton x == skeleton f) :=
    List.mem_filter.mpr ⟨he, by simp [hne, hs]⟩
  simp only [Bool.or_eq_true, beq_iff_eq] at h2
  rcases h2 with (h3 | h3) | h3
  · simp only [List.isEmpty_iff] at h3
    rw [h3] at hmem
    simp at hmem
  · exact .inl h3
  · exact .inr h3

namespace Example

/-- A Cyrillic `а` (U+0430) beside a Latin `a`: byte-distinct, one skeleton (both are already in NFC). -/
theorem cyrillic_a : "а".toList.map skeletonChar = "a".toList.map skeletonChar ∧ "а" ≠ "a" := by decide

end Example

end GaiMua.Language.Lexicon
