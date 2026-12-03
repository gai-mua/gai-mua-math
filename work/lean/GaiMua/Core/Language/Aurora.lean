module

public import GaiMua.Core.Universe.Boundary

/-!
# Chapter 54: AURORA and the identity ladder

* **Status and authority** (`[GM-AUR-001]`–`[GM-AUR-004]`). The proof status is a type with one value, `none`: a
  judgment cannot carry another, and its wire form admits no promotable value (`ProofStatus.ofWire_none`). A parse, a
  typed expression, a presentation or a confidence score is recorded with what it establishes. Authority combines by
  minimum, so any number of zero-authority artifacts combine to zero (`combine_zero`); reading a receipt, a theorem or
  a world confers nothing.
* **The lifecycle** (`[GM-AUR-005]`–`[GM-AUR-009]`). Source closure binds before scope; ambiguity is kept as a
  candidate set; an acceptance carries a non-empty trace by construction and seals as an experimental judgment; a
  correction is a successor; editions are not relabelled; composition is partial, unions obligations without deletion
  (`compose_obligations`), keeps the least permissive ceiling and never upgrades an unknown (`compose_unknown`).
* **The invariants** (`[GM-AUR-010]`–`[GM-AUR-014]`), **worlds and manifestations** (`[GM-AUR-015]`, `[GM-AUR-016]`),
  **transport and reconstruction** (`[GM-AUR-017]`–`[GM-AUR-020]`).
* **The identity ladder** (`[GM-AUR-021]`–`[GM-AUR-025]`). The witness of a judgment has the carrier of its rung
  (`Rung.Witness`), so a judgment at one rung is not decoded at another (`decodeAs_other`). A request names one rung,
  its consumer and its eliminations; a judgment licenses only the eliminations of its rung (`judgeIdentity_sound`); a
  refusal names the rung, the missing coordinate and the closing evidence, and is not inequality. Mixed composition
  emits the lower rung with the eliminations both inputs license (`composeMixed_within`).
* **History and compression** (`[GM-AUR-026]`–`[GM-AUR-029]`), **the kernel** (`[GM-AUR-030]`–`[GM-AUR-032]`).
-/

@[expose] public section

namespace GaiMua.Language.Aurora

open Check Identity Universe

/-! ## §54.1 Status -/

/-- The proof status of a manifestation-layer judgment: one value. -/
inductive ProofStatus where
  | none
  deriving DecidableEq, Repr

def ProofStatus.ofWire : String → Option ProofStatus
  | "none" => some .none
  | _ => Option.none

/-- `[GM-AUR-001]`: the field is never null and admits no promotable value. -/
@[gaimua_req "GM-AUR-001"]
def readStatus (field : Option String) (enumeration : List String) : J ProofStatus := do
  let some s := field | refuse "F-AUR-STATUS-NULLABLE" "proof_status" "the proof status is a non-nullable field"
  req (enumeration == ["none"]) "F-AUR-STATUS-NULLABLE" "enumeration"
    "the proof status is serialised as the single value none, not as an enumeration with a proved value"
  match ProofStatus.ofWire s with
  | some p => pure p
  | Option.none => refuse "F-AUR-STATUS-NULLABLE" "proof_status" s!"{s} is not a manifestation-layer proof status"

@[gaimua_req "GM-AUR-001"]
theorem ProofStatus.ofWire_none {s : String} {p : ProofStatus} (h : ProofStatus.ofWire s = some p) : s = "none" := by
  unfold ProofStatus.ofWire at h; split at h <;> simp_all

/-- What each artefact establishes (§54.1). -/
def establishes : String → Option String
  | "parse" => some "the input is recognised by the grammar"
  | "typed_expression" => some "the expression is formed under the edition's rules"
  | "presentation" => some "the record is rendered"
  | "confidence" => some "a model reported a score"
  | _ => Option.none

/-- `[GM-AUR-002]`. -/
@[gaimua_req "GM-AUR-002"]
def recordArtefact (kind claimed : String) : J String := do
  let some e := establishes kind | refuse "F-AUR-PARSE-AS-VALIDATION" "kind" s!"{kind} is not a recorded artefact kind"
  req (claimed == "recorded") "F-AUR-PARSE-AS-VALIDATION" "claimed"
    s!"a {kind} is not validation; it establishes only that {e}"
  pure e

/-! ## §54.2 Authority -/

/-- Authority combines by minimum: it does not add. -/
def combine (as : List Nat) : Nat := as.foldl min (as.headD 0)

theorem foldl_min_le : ∀ (as : List Nat) (b : Nat), as.foldl min b ≤ b
  | [], _ => Nat.le_refl _
  | a :: as, b => Nat.le_trans (foldl_min_le as (min b a)) (Nat.min_le_left _ _)

theorem foldl_min_mem_le : ∀ (as : List Nat) (b : Nat), ∀ a ∈ as, as.foldl min b ≤ a
  | [], _, _, h => by simp at h
  | x :: as, b, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (foldl_min_le as _) (Nat.min_le_right _ _)
    · exact foldl_min_mem_le as _ a h

/-- `[GM-AUR-003]`: a combination is never above any component; zero-authority artifacts, however many, give zero. -/
@[gaimua_req "GM-AUR-003"]
theorem combine_le (as : List Nat) : ∀ a ∈ as, combine as ≤ a := foldl_min_mem_le as _

@[gaimua_req "GM-AUR-003"]
theorem combine_zero (as : List Nat) (h : ∀ a ∈ as, a = 0) : combine as = 0 := by
  cases as with
  | nil => rfl
  | cons a as => exact Nat.eq_zero_of_le_zero (h a List.mem_cons_self ▸ combine_le _ a List.mem_cons_self)

@[gaimua_req "GM-AUR-003"]
def claimFromComponents (authorities : List Nat) (principalChecked : Bool) : J Unit := do
  req (combine authorities > 0) "F-AUR-AUTHORITY-COMPOSED" "components"
    "a combination of zero-authority artifacts has no authority, however many there are"
  req principalChecked "F-AUR-AUTHORITY-COMPOSED" "principal"
    "the principal responsible for the effect checks the relation between components"

/-- What reading each kind of source permits (§54.2). -/
def readingPermits : String → List String
  | "external_receipt" => ["record_reference", "type_reference"]
  | "published_theorem" => ["preserve_citation", "scoped_premise"]
  | "active_world" => ["form_views"]
  | _ => []

/-- `[GM-AUR-004]`. -/
@[gaimua_req "GM-AUR-004"]
def actOnReading (source effect : String) : J Unit :=
  req ((readingPermits source).contains effect) "F-AUR-CEILING-TRANSFERRED" "effect"
    s!"reading a {source} permits {readingPermits source}, not {effect}"

/-! ## §54.3 The lifecycle -/

inductive Stage where
  | received | sourceClosed | scoped | parsed | contextChecked | traced | sealed
  deriving DecidableEq, Repr

def Stage.next : Stage → Option Stage
  | .received => some .sourceClosed
  | .sourceClosed => some .scoped
  | .scoped => some .parsed
  | .parsed => some .contextChecked
  | .contextChecked => some .traced
  | .traced => some .sealed
  | .sealed => Option.none

/-- `[GM-AUR-005]`: source closure binds before scope; a moving edition, absent generated provenance or a forbidden
effect is refused. -/
@[gaimua_req "GM-AUR-005"]
def selectScope (stage : Stage) (edition : String) (generatedProvenance : Bool) (effect : String) : J Unit := do
  req (stage == .sourceClosed) "F-AUR-CLOSURE-SKIPPED" "stage" "scope is selected after source closure binds"
  req (edition != "latest" && !edition.isEmpty) "F-AUR-CLOSURE-SKIPPED" "edition" "a request binds one immutable edition"
  req generatedProvenance "F-AUR-CLOSURE-SKIPPED" "provenance" "generated provenance is declared"
  req (effect == "experimental_judgment") "F-AUR-CLOSURE-SKIPPED" "effect"
    s!"{effect} is not an effect a manifestation-layer request may demand"

/-- A parse outcome: an ambiguous parse is a candidate set with spans and obligations. -/
inductive ParseOutcome where
  | unique (tree : String)
  | ambiguous (candidates : List (String × String)) (obligations : List String)
  | failed (span : String)
  deriving DecidableEq, Repr

/-- `[GM-AUR-006]`. -/
@[gaimua_req "GM-AUR-006"]
def resolveParse (o : ParseOutcome) (selected : Option String) (reportedAs : String) : J Unit :=
  match o with
  | .ambiguous cs obls => do
    req (selected.isNone) "F-AUR-AMBIGUITY-RESOLVED" "selected" "a convenient tree is not selected from an ambiguous set"
    req (reportedAs == "ambiguous") "F-AUR-AMBIGUITY-RESOLVED" "reported" "an ambiguous parse is not a failure"
    req (cs.length ≥ 2 && cs.all (!·.2.isEmpty) && !obls.isEmpty) "F-AUR-AMBIGUITY-RESOLVED" "candidates"
      "the candidate trees are kept with their source spans and resolver obligations"
  | _ => .ok ()

inductive UnknownCause where
  | resourceExhaustion | unsupportedRule | ambiguity | missingModelFact | checkerIncompleteness
  deriving DecidableEq, Repr

/-- The three dispositions; an acceptance has a non-empty trace by construction. -/
inductive Disposition where
  | accept (first : String) (rest : List String) (obligations : List String)
  | reject (failedPremise : String)
  | unknown (cause : UnknownCause)
  deriving DecidableEq, Repr

structure Sealed where
  edition : String
  disposition : Disposition
  obligations : List String
  predecessor : Option (String × String)
  ceiling : Nat
  proofStatus : ProofStatus := .none
  deriving DecidableEq, Repr

/-- `[GM-AUR-007]`: a correction is a successor citing its predecessor with a reason. -/
@[gaimua_req "GM-AUR-007"]
def correct (inPlace : Bool) (predecessor reason : String) : J Unit :=
  req (!inPlace && !predecessor.isEmpty && !reason.isEmpty) "F-AUR-ARTIFACT-REWRITTEN" "successor"
    "a correction creates a successor pointing back to its predecessor with a declared reason"

@[gaimua_req "GM-AUR-007"]
theorem sealed_status (s : Sealed) : s.proofStatus = .none := by cases s.proofStatus; rfl

def transportFacets : List String := ["preserved", "reflected", "weakened", "unknown"]

/-- `[GM-AUR-008]`. -/
@[gaimua_req "GM-AUR-008"]
def useAcrossEditions (sealed current : String) (transport : List (String × List String)) : J Unit :=
  if sealed == current then .ok () else
  req (transportFacets.all fun f => (transport.lookup f).isSome) "F-AUR-EDITION-RELABELLED" "transport"
    "a judgment sealed under one edition is not relabelled; a cross-edition transport states what is preserved, reflected, weakened or unknown"

def Disposition.isUnknown : Disposition → Bool
  | .unknown _ => true
  | _ => false

/-- Partial composition (§54.3). -/
@[gaimua_req "GM-AUR-009"]
def compose (a b : Sealed) (compatible : Bool) (strongerPremise : Bool) : J Sealed := do
  req (compatible && a.edition == b.edition) "F-AUR-COMPOSITION-UPGRADED" "compatibility"
    "editions, contexts, subjects, indices and closure policies are compatible"
  req (!strongerPremise) "F-AUR-COMPOSITION-UPGRADED" "premise" "the second consumes a stronger premise than the first supplies"
  let d := match a.disposition, b.disposition with
    | .unknown c, _ => .unknown c
    | _, .unknown c => .unknown c
    | .reject p, _ => .reject p
    | _, .reject p => .reject p
    | .accept f r o, .accept f' r' o' => .accept f (r ++ f' :: r') (o ++ o')
  pure ⟨a.edition, d, a.obligations ++ b.obligations.filter (!a.obligations.contains ·), Option.none,
    min a.ceiling b.ceiling, .none⟩

/-- `[GM-AUR-009]`: composition keeps every obligation and the least permissive ceiling. -/
@[gaimua_req "GM-AUR-009"]
theorem compose_obligations {a b c : Sealed} {x y : Bool} (h : compose a b x y = .ok c) :
    (∀ o ∈ a.obligations, o ∈ c.obligations) ∧ (∀ o ∈ b.obligations, o ∈ c.obligations) ∧
      c.ceiling ≤ a.ceiling ∧ c.ceiling ≤ b.ceiling := by
  unfold compose at h
  obtain ⟨_, h⟩ := req_bind_ok h
  obtain ⟨_, h⟩ := req_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨fun o ho => List.mem_append_left _ ho, fun o ho => ?_, Nat.min_le_left _ _, Nat.min_le_right _ _⟩
  by_cases hc : a.obligations.contains o
  · exact List.mem_append_left _ (List.contains_iff_mem.mp hc)
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨ho, by simpa using hc⟩)

/-- `[GM-AUR-009]`: an unknown is not upgraded by composition. -/
@[gaimua_req "GM-AUR-009"]
theorem compose_unknown {a b c : Sealed} {x y : Bool} (h : compose a b x y = .ok c)
    (hu : a.disposition.isUnknown = true ∨ b.disposition.isUnknown = true) : c.disposition.isUnknown = true := by
  unfold compose at h
  obtain ⟨_, h⟩ := req_bind_ok h
  obtain ⟨_, h⟩ := req_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  rcases ha : a.disposition with _ | _ | _ <;> rcases hb : b.disposition with _ | _ | _ <;>
    simp_all [Disposition.isUnknown]

@[gaimua_req "GM-AUR-009"]
def composeReport (a b : Disposition) (reported : String) : J Unit :=
  req (!(a.isUnknown || b.isUnknown) || reported == "unknown") "F-AUR-COMPOSITION-UPGRADED" "reported"
    "an unknown composed with an acceptance stays unknown"

/-! ## §54.4 The invariants -/

/-- `[GM-AUR-010]`. -/
@[gaimua_req "GM-AUR-010"]
def carryLineage (generated : Bool) (locator role : String) (roleMatters : Bool) : J Unit :=
  req (!generated || !roleMatters || (!locator.isEmpty && !role.isEmpty)) "F-AUR-LINEAGE-HIDDEN" "lineage"
    "generated or assisted lineage keeps its locator and evidence role; a digest alone does not stand for it"

/-- `[GM-AUR-011]`: an obligation is discharged only by the evidence type its closure condition names. -/
@[gaimua_req "GM-AUR-011"]
def discharge (closesBy evidenceType : String) : J Unit := do
  req (!["reformatting", "confidence", "agreement", "omission"].contains closesBy) "F-AUR-OBLIGATION-DROPPED" "closes_by"
    s!"{closesBy} is not an evidence type a closure condition may name"
  req (evidenceType == closesBy) "F-AUR-OBLIGATION-DROPPED" "evidence"
    s!"the closure condition names {closesBy}; {evidenceType} does not remove the obligation"

def strengthenedWords : List String := ["valid", "true", "proved", "verified", "correct"]

/-- `[GM-AUR-012]`. -/
@[gaimua_req "GM-AUR-012"]
def render (shown : List String) (label : String) : J Unit := do
  req (["edition", "experimental_status", "open_obligations", "authority_ceiling", "full_record_route"].all shown.contains)
    "F-AUR-RENDER-STRENGTHENED" "shown"
    "a rendering shows the edition, the experimental status, the open-obligation count, the authority ceiling and the route to the record"
  req (!strengthenedWords.contains label) "F-AUR-RENDER-STRENGTHENED" "label"
    s!"an experimental acceptance is not displayed as {label}"

/-- `[GM-AUR-013]`: a later success supersedes a refusal through a successor edge, and the refusal stays. -/
@[gaimua_req "GM-AUR-013"]
def supersede (lineage : List String) (refusal : String) (successorEdge : Bool) : J Unit :=
  req (lineage.contains refusal && successorEdge) "F-AUR-HISTORY-SELECTIVE" "lineage"
    "refusals and unknown outcomes stay in lineage; a success supersedes them through a successor edge"

def recordKinds : List String :=
  ["parse_tree", "type_judgment", "model_interpretation", "theorem_statement", "proof_receipt", "status_decision",
   "publication_authorisation"]

/-- `[GM-AUR-014]`. -/
@[gaimua_req "GM-AUR-014"]
def representKinds (flagged : List String) : J Unit :=
  req (flagged.length ≤ 1) "F-AUR-GENERIC-VALIDATED" "flag" s!"one validated flag does not stand for {flagged}"

@[gaimua_req "GM-AUR-014"]
def readNegative (basis conclusion : String) : J Unit :=
  req (!(["bounded_failure", "no_model_found", "absent_from_view"].contains basis &&
      ["underivable", "inconsistent", "nonexistent"].contains conclusion)) "F-AUR-OPEN-WORLD-CLOSED" "conclusion"
    s!"a {basis} does not establish that the subject is {conclusion}"

/-! ## §54.5 Worlds and manifestations -/

/-- `[GM-AUR-015]`. -/
@[gaimua_req "GM-AUR-015"]
def formWorld (level : Option Nat) (laws sources : List String) (merge : String) (importObligations : List String) :
    J Unit := do
  req (level.isSome && !laws.isEmpty && !sources.isEmpty) "F-AUR-BARE-OBJECT" "world"
    "a world edition declares its universe level, laws and source bindings"
  req (merge == "none" || (merge == "declared_import" && !importObligations.isEmpty)) "F-AUR-BARE-OBJECT" "import"
    "world editions do not merge by last write; an import is a declared structural composition with its obligations"

/-- `[GM-AUR-016]`. -/
@[gaimua_req "GM-AUR-016"]
def manifestation (world species : String) (operations : List String) : J Unit :=
  req (!world.isEmpty && !species.isEmpty && !operations.isEmpty) "F-AUR-BARE-OBJECT" "binding"
    "a payload without its world edition, species and admissible operations is a value, not a manifestation"

/-! ## §54.6 Transport, witnesses, reconstruction -/

structure Transport where
  source : String
  target : String
  predicate : String
  edition : String
  history : String
  deriving DecidableEq, Repr

/-- `[GM-AUR-017]`: a transport supplies exactly its direction and predicate. -/
@[gaimua_req "GM-AUR-017"]
def useTransport (ts : List Transport) (src tgt predicate : String) : J Unit :=
  req (ts.any fun t => t.source == src && t.target == tgt && t.predicate == predicate && !t.edition.isEmpty &&
      !t.history.isEmpty) "F-AUR-TRANSPORT-REVERSED" "transport"
    s!"no registered transport from {src} to {tgt} preserving {predicate}; a reverse or another predicate is not inferred"

/-- A transport is used only along a registered transport with that source, target and preserved predicate. -/
@[gaimua_req "GM-AUR-017"]
theorem useTransport_sound {ts : List Transport} {s t p : String} (h : useTransport ts s t p = .ok ()) :
    ∃ x ∈ ts, x.source = s ∧ x.target = t ∧ x.predicate = p := by
  have := List.any_eq_true.mp (req_ok h)
  obtain ⟨x, hx, hb⟩ := this
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨x, hx, hb.1.1.1.1, hb.1.1.1.2, hb.1.1.2⟩

inductive ClaimRecord where
  | declaration (claim : String)
  | receipt (checker subject environment : String)
  | proposition (statement : String)
  deriving DecidableEq, Repr

/-- `[GM-AUR-018]`. -/
@[gaimua_req "GM-AUR-018"]
def presentAsReceipt : ClaimRecord → J Unit
  | .receipt c s e => req (!c.isEmpty && !s.isEmpty && !e.isEmpty) "F-AUR-DECLARATION-AS-RECEIPT" "receipt"
      "a receipt names its checker, subject and environment"
  | _ => refuse "F-AUR-DECLARATION-AS-RECEIPT" "record" "a declaration or a proposition is not a checker receipt"

/-- `[GM-AUR-019]`. -/
@[gaimua_req "GM-AUR-019"]
def reconstruct (candidates : List (String × String)) (equivalence : String) (selected : Option String)
    (selectionAuthority : Bool) : J Unit := do
  req (candidates.all (!·.2.isEmpty) && (candidates.length ≤ 1 || !equivalence.isEmpty)) "F-AUR-CANDIDATE-SELECTED"
    "candidates" "surviving candidates are kept with their distinguishing data and the declared equivalence"
  req (selected.isNone || selectionAuthority || candidates.length ≤ 1) "F-AUR-CANDIDATE-SELECTED" "selected"
    "one candidate is not chosen without an independent selection authority"

/-- `[GM-AUR-020]`. -/
@[gaimua_req "GM-AUR-020"]
def reportEffectivity (checked reported : String) : J Unit :=
  req (!(["compatibility", "cocycle"].contains checked && reported == "effective")) "F-AUR-COMPATIBILITY-AS-EFFECTIVITY"
    "reported" "compatibility and cocycle checks concern local data; effectivity is a separate question"

@[gaimua_req "GM-AUR-020"]
def alienTransport (crossesBoundary : Bool) (bridge : List String) : J Unit :=
  req (!crossesBoundary || ["source_world", "target_world", "source_subject", "target_subject", "direction"].all bridge.contains)
    "F-AUR-COMPATIBILITY-AS-EFFECTIVITY" "bridge"
    "an alien transport carries a bridge obligation naming the two worlds, the two subjects and the direction"

/-! ## §54.7 The identity ladder -/

inductive Rung where
  | observed | artifact | history | compression | equivalence | definitional
  deriving DecidableEq, Repr

def Rung.index : Rung → Nat
  | .observed => 0 | .artifact => 1 | .history => 2 | .compression => 3 | .equivalence => 4 | .definitional => 5

def Rung.ofIndex? : Nat → Option Rung
  | 0 => some .observed | 1 => some .artifact | 2 => some .history | 3 => some .compression
  | 4 => some .equivalence | 5 => some .definitional | _ => Option.none

def Rung.tag (r : Rung) : String := s!"I{r.index}"

structure ObservationWitness where
  query : String
  edition : String
  left : String
  right : String
  mode : String
  deriving DecidableEq, Repr

structure ArtifactIdentityWitness where
  domain : String
  schemaEdition : String
  canonicaliser : String
  bytes : String
  roles : String
  deriving DecidableEq, Repr

structure HistoryCompatibilityWitness where
  leftHead : String
  rightHead : String
  relation : String
  deriving DecidableEq, Repr

structure CompressionWitness where
  plan : String
  ledger : String
  deriving DecidableEq, Repr

structure EquivalenceWitness where
  relation : String
  edition : String
  invariants : String
  deriving DecidableEq, Repr

structure ConversionWitness where
  calculus : String
  context : String
  trace : String
  deriving DecidableEq, Repr

/-- The carrier of each rung. -/
def Rung.Witness : Rung → Type
  | .observed => ObservationWitness
  | .artifact => ArtifactIdentityWitness
  | .history => HistoryCompatibilityWitness
  | .compression => CompressionWitness
  | .equivalence => EquivalenceWitness
  | .definitional => ConversionWitness

/-- The witness coordinates of each rung, in the order of its carrier. -/
def Rung.coordinates : Rung → List String
  | .observed => ["query", "edition", "left_snapshot", "right_snapshot", "comparison_mode"]
  | .artifact => ["canonicalisation_domain", "schema_edition", "canonicaliser_digest", "canonical_bytes", "role_compatibility"]
  | .history => ["left_head", "right_head", "compatibility_relation"]
  | .compression => ["compression_plan", "loss_ledger"]
  | .equivalence => ["relation", "relation_edition", "preserved_invariants"]
  | .definitional => ["calculus_edition", "context", "conversion_trace"]

inductive Elim where
  | replayAnswer | byteInterchange | sharedLineage | viewForNamedQueries | invariantSubstitution | typeSubstitution
  | proofDependency | historyReplacement | sourceSuppression
  deriving DecidableEq, Repr

def Elim.all : List Elim :=
  [.replayAnswer, .byteInterchange, .sharedLineage, .viewForNamedQueries, .invariantSubstitution, .typeSubstitution,
   .proofDependency, .historyReplacement, .sourceSuppression]

def Elim.name : Elim → String
  | .replayAnswer => "replay_answer" | .byteInterchange => "byte_interchange" | .sharedLineage => "shared_lineage"
  | .viewForNamedQueries => "view_for_named_queries" | .invariantSubstitution => "invariant_substitution"
  | .typeSubstitution => "type_substitution" | .proofDependency => "proof_dependency"
  | .historyReplacement => "history_replacement" | .sourceSuppression => "source_suppression"

def Elim.ofName? (s : String) : Option Elim := Elim.all.find? (·.name == s)

/-- What each rung licenses (§54.7, the table). -/
def Rung.licenses : Rung → List Elim
  | .observed => [.replayAnswer]
  | .artifact => [.byteInterchange]
  | .history => [.sharedLineage]
  | .compression => [.viewForNamedQueries]
  | .equivalence => [.invariantSubstitution]
  | .definitional => [.typeSubstitution, .proofDependency]

structure IdentityRequest where
  rung : Rung
  consumer : String
  eliminations : List Elim
  deriving DecidableEq, Repr

structure IdentityJudgment where
  rung : Rung
  witness : rung.Witness
  consumer : String
  permitted : List Elim
  proofStatus : ProofStatus := .none

/-- A refusal: the rung, the missing coordinate and the evidence that would close it — never inequality. -/
structure Refusal where
  rung : Rung
  missing : String
  closing : String
  deriving DecidableEq, Repr

def lookupCoord (cs : List (String × String)) (k : String) : Option String :=
  (cs.lookup k).bind fun v => if v.isEmpty then Option.none else some v

/-- Build the carrier of a rung from its coordinates. -/
def Rung.build (cs : List (String × String)) : (r : Rung) → Option r.Witness
  | .observed => do
    pure (⟨← lookupCoord cs "query", ← lookupCoord cs "edition", ← lookupCoord cs "left_snapshot",
      ← lookupCoord cs "right_snapshot", ← lookupCoord cs "comparison_mode"⟩ : ObservationWitness)
  | .artifact => do
    pure (⟨← lookupCoord cs "canonicalisation_domain", ← lookupCoord cs "schema_edition",
      ← lookupCoord cs "canonicaliser_digest", ← lookupCoord cs "canonical_bytes",
      ← lookupCoord cs "role_compatibility"⟩ : ArtifactIdentityWitness)
  | .history => do
    pure (⟨← lookupCoord cs "left_head", ← lookupCoord cs "right_head", ← lookupCoord cs "compatibility_relation"⟩ :
      HistoryCompatibilityWitness)
  | .compression => do pure (⟨← lookupCoord cs "compression_plan", ← lookupCoord cs "loss_ledger"⟩ : CompressionWitness)
  | .equivalence => do
    pure (⟨← lookupCoord cs "relation", ← lookupCoord cs "relation_edition", ← lookupCoord cs "preserved_invariants"⟩ :
      EquivalenceWitness)
  | .definitional => do
    pure (⟨← lookupCoord cs "calculus_edition", ← lookupCoord cs "context", ← lookupCoord cs "conversion_trace"⟩ :
      ConversionWitness)

/-- `[GM-AUR-021]`: a request names one rung, its consumer and its eliminations. -/
@[gaimua_req "GM-AUR-021"]
def checkRequest (rungs : List Nat) (consumer : String) (elims : List String) : J IdentityRequest := do
  let [i] := rungs | refuse "F-AUR-USE-UNDECLARED" "requested_rank" "an identity request names exactly one rung"
  let some r := Rung.ofIndex? i | refuse "F-AUR-USE-UNDECLARED" "requested_rank" s!"I{i} is not a rung"
  req (!consumer.isEmpty) "F-AUR-USE-UNDECLARED" "consumer_ref" "an identity request names its consumer"
  req (!elims.isEmpty) "F-AUR-USE-UNDECLARED" "requested_eliminations"
    "a request without its intended eliminations is malformed, not weak"
  let some es := elims.mapM Elim.ofName? | refuse "F-AUR-USE-UNDECLARED" "requested_eliminations" "an unknown elimination"
  pure ⟨r, consumer, es⟩

/-- `[GM-AUR-021]`, `[GM-AUR-025]`: judge a request from its witness coordinates. -/
@[gaimua_req "GM-AUR-021" "GM-AUR-025"]
def judgeIdentity (rq : IdentityRequest) (cs : List (String × String)) : Except Refusal IdentityJudgment :=
  match rq.rung.coordinates.find? (lookupCoord cs · |>.isNone) with
  | some k => .error ⟨rq.rung, k, s!"the {k} of the {rq.rung.tag} witness"⟩
  | Option.none =>
    match rq.eliminations.find? (!rq.rung.licenses.contains ·) with
    | some e => .error ⟨rq.rung, "elimination", s!"{e.name} is licensed at another rung; request it there with its own witness"⟩
    | Option.none =>
      match rq.rung.build cs with
      | some w => .ok ⟨rq.rung, w, rq.consumer, rq.eliminations, .none⟩
      | Option.none => .error ⟨rq.rung, "witness", "the coordinates of the rung"⟩

/-- A judgment is at the requested rung, for the requesting consumer, and licenses only its rung's eliminations. -/
@[gaimua_req "GM-AUR-021" "GM-AUR-023"]
theorem judgeIdentity_sound {rq : IdentityRequest} {cs : List (String × String)} {j : IdentityJudgment}
    (h : judgeIdentity rq cs = .ok j) :
    j.rung = rq.rung ∧ j.consumer = rq.consumer ∧ ∀ e ∈ j.permitted, e ∈ j.rung.licenses := by
  unfold judgeIdentity at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hn
      split at h
      · cases h
        refine ⟨rfl, rfl, fun e he => ?_⟩
        have := List.find?_eq_none.mp hn e he
        simpa using this
      · cases h

/-- `[GM-AUR-022]`: a judgment decodes only at its own rung. -/
def decodeAs (r : Rung) (j : IdentityJudgment) : Option r.Witness :=
  if h : j.rung = r then some (h ▸ j.witness) else Option.none

@[gaimua_req "GM-AUR-022"]
theorem decodeAs_other {r : Rung} {j : IdentityJudgment} (h : j.rung ≠ r) : decodeAs r j = Option.none := by
  simp [decodeAs, h]

@[gaimua_req "GM-AUR-022"]
def retag (fromRung toRung : Nat) : J Unit :=
  req (fromRung == toRung) "F-AUR-RUNG-PROJECTED" "rank"
    "a judgment at one rung is not deserialised, projected or composed as another; the carriers differ by construction"

/-- `[GM-AUR-023]`: a judgment is used by its consumer; delegation names what transfers. -/
@[gaimua_req "GM-AUR-023"]
def useJudgment (j : IdentityJudgment) (consumer : String) (delegation : List String) : J Unit :=
  req (consumer == j.consumer || ["eliminations", "snapshots", "expirations"].all delegation.contains)
    "F-AUR-CONSUMER-ESCALATED" "consumer" s!"the judgment was issued for {j.consumer}; another consumer submits a new request"

/-- `[GM-AUR-024]`: mixed composition emits the lower rung with the eliminations both inputs license. -/
@[gaimua_req "GM-AUR-024"]
def composeMixed (a b : Rung) (ea eb : List Elim) (asBoolean : Bool) : J (Rung × List Elim) := do
  req (!asBoolean) "F-AUR-MIXED-COERCED" "result" "mixed-rung evidence is not coerced to a common Boolean"
  let r := if a.index ≤ b.index then a else b
  let es := ea.filter fun e => eb.contains e && r.licenses.contains e
  pure (r, es)

@[gaimua_req "GM-AUR-024"]
theorem composeMixed_within {a b r : Rung} {ea eb es : List Elim} {x : Bool} (h : composeMixed a b ea eb x = .ok (r, es)) :
    (r = a ∨ r = b) ∧ ∀ e ∈ es, e ∈ ea ∧ e ∈ eb ∧ e ∈ r.licenses := by
  unfold composeMixed at h
  obtain ⟨_, h⟩ := req_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨by split <;> simp, fun e he => ?_⟩
  simp only [List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at he
  exact ⟨he.1, he.2.1, he.2.2⟩

/-- `[GM-AUR-025]`: a refusal reads as the authority not obtained. -/
@[gaimua_req "GM-AUR-025"]
def readRefusal (r : Refusal) (readAs : String) : J Unit := do
  req (!r.missing.isEmpty && !r.closing.isEmpty) "F-AUR-REFUSAL-AS-INEQUALITY" "refusal"
    "a refusal names the rung requested, the missing witness coordinate and the closing evidence"
  req (readAs == "authority_not_obtained") "F-AUR-REFUSAL-AS-INEQUALITY" "reading"
    s!"a refusal at {r.rung.tag} does not establish that the subjects differ"

/-! ## §54.8 History and compression -/

structure LossLedger where
  retained : List String
  lost : List String
  unknown : List String
  recoverable : List (String × String × String)
  prohibited : List (String × String × String)
  weakened : List Nat
  omitted : List String
  obligations : List String
  forbidden : List String
  deriving DecidableEq, Repr

/-- `[GM-AUR-026]`. -/
@[gaimua_req "GM-AUR-026"]
def checkLedger (label : String) (l : Option LossLedger) : J Unit := do
  req (label != "lossy" && label != "lossless") "F-AUR-LOSS-BINARY" "label"
    "a binary lossy or lossless label is not a loss record; the ledger has five dimensions"
  let some l := l | refuse "F-AUR-LOSS-BINARY" "ledger" "a compression emits its five-dimension loss ledger"
  req (!l.retained.isEmpty && !l.forbidden.isEmpty) "F-AUR-LOSS-BINARY" "ledger"
    "the retained dimensions and the forbidden downstream uses are non-empty"
  req (l.recoverable.all fun (_, p, loc) => !p.isEmpty && !loc.isEmpty) "F-AUR-LOSS-BINARY" "recoverable"
    "a recoverable dimension names its predecessor and locator"

@[gaimua_req "GM-AUR-026"]
def useView (l : LossLedger) (use : String) : J Unit :=
  req (!l.forbidden.contains use) "F-AUR-VIEW-AS-SOURCE" "use" s!"the compressed view may not serve {use}"

/-- `[GM-AUR-027]`: the three claims are separate. -/
@[gaimua_req "GM-AUR-027"]
def inferClaim (established inferred : String) : J Unit :=
  req (established == inferred) "F-AUR-VIEW-AS-SOURCE" "claim"
    s!"{established} does not imply {inferred}: named queries, reversibility and derivability are three claims"

/-- `[GM-AUR-028]`. -/
@[gaimua_req "GM-AUR-028"]
def requestCollapse (derived : Bool) (missing : List String) (reportedAs : String) : J Unit := do
  req (derived || !missing.isEmpty) "F-AUR-COLLAPSE-AS-THEOREM" "obligations"
    "without a derivation the distinction is kept and the missing obligations are emitted"
  req (derived || reportedAs == "no_derivation_in_registry") "F-AUR-COLLAPSE-AS-THEOREM" "reported"
    "absence of a derivation in a bounded registry does not show that none exists"

inductive History where
  | observation (events : List String)
  | authority (events : List String)
  | payload (events : List String)
  deriving DecidableEq, Repr

def History.kind : History → String
  | .observation _ => "observation" | .authority _ => "authority" | .payload _ => "payload"

/-- `[GM-AUR-029]`. -/
@[gaimua_req "GM-AUR-029"]
def mergeHistories (hs : List History) : J Unit :=
  req (hs.all fun h => h.kind == (hs.headD (.observation [])).kind) "F-AUR-HISTORIES-MERGED" "histories"
    "observation, authority and payload histories answer different questions and are not merged into one graph"

/-! ## §54.9–§54.10 The kernel -/

/-- `[GM-AUR-030]`. -/
@[gaimua_req "GM-AUR-030"]
def citeNonCollapse (as : String) : J Unit :=
  req (as == "enforcement_policy") "F-AUR-NONCOLLAPSE-AS-THEOREM" "status"
    "non-collapse is an enforcement policy over the registered rules, not a theorem about identity"

/-- The fragments AURORA-K0 specifies a finite decision procedure for (Chapter 71). -/
def decidedFragments : List String :=
  ["lexical_admissibility", "unique_parsing", "context_formation", "formation_checking", "definitional_equality",
   "equivalence_and_compression_formation", "trace_replay"]

/-- `[GM-AUR-031]`. -/
@[gaimua_req "GM-AUR-031"]
def claimDecidable (fragment procedure : String) : J Unit :=
  req (decidedFragments.contains fragment && !procedure.isEmpty) "F-AUR-NONCOLLAPSE-AS-THEOREM" "fragment"
    s!"decidability is claimed for the kernel's specified fragments with their procedures; {fragment} is not one"

/-- `[GM-AUR-032]`. -/
@[gaimua_req "GM-AUR-032"]
def citeReplay (as : String) : J Unit :=
  req (as == "trace_reproducibility") "F-AUR-NONCOLLAPSE-AS-THEOREM" "reading"
    "a replay match establishes trace reproducibility only, not the semantic validity of the rule table"

/-! ## §54.13 Worked example -/

namespace Example

def coords : List (String × String) :=
  [("query", "q1"), ("edition", "e1"), ("left_snapshot", "s1"), ("right_snapshot", "s2"), ("comparison_mode", "exact")]

def request (r : Rung) (es : List Elim) : IdentityRequest := ⟨r, "consumer:indexer", es⟩

/-- Observed agreement is witnessed and licenses replay of that answer. -/
example : (judgeIdentity (request .observed [.replayAnswer]) coords).isOk = true := by decide +kernel

/-- Every higher rung is refused for the missing witness coordinate. -/
example : (judgeIdentity (request .equivalence [.invariantSubstitution]) coords).toOption.isNone = true := by
  decide +kernel

/-- Reusing the agreement as a proof dependency is refused at the observed rung. -/
example : (judgeIdentity (request .observed [.proofDependency]) coords).toOption.isNone = true := by decide +kernel

end Example

end GaiMua.Language.Aurora
