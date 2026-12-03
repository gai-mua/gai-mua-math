module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Bytes.Unicode

/-!
# Chapter 46: GRA, the source-audited research lane

* **Ceiling and retrieval** (`[GM-GRA-001]`, `[GM-GRA-002]`). A lane output carries `S` at most unless independent
  evidence under Chapter 27 is bound; a retrieved statement is candidate evidence with its locator, and relevance
  establishes no applicability, currency or truth.
* **Normalisation and coordinates** (`[GM-GRA-003]`, `[GM-GRA-004]`, `[GM-GRA-009]`). The original is retained beside
  its normalisation, which is NFC over the pinned tables (`Unicode.nfc`) or preservation, never a compatibility form
  (`normalisation_sound`); a statement carries a printed page coordinate found in the page table of its witness,
  never a digital index alone; each derived layer binds parent, policy, producer, validation, uncertainty and loss.
* **Ledgers and graphs** (`[GM-GRA-005]`, `[GM-GRA-006]`, `[GM-GRA-007]`). The four ledgers are separate; an entry is
  recorded only in its own ledger; a graph edge carries its relation and ledger, and no conclusion is drawn from a
  path; agreement with a retrieved statement is no evidence, and a disagreement goes to the migration gate.
* **Events and lineage** (`[GM-GRA-010]`, `[GM-GRA-011]`, `[GM-GRA-008]`). An operator event binds its locators and
  configurations, keeps an ambiguous extraction ambiguous, and enters the review queue, not the graph; a descendant
  relation names its kind of six and is never inferred from similarity, centrality, chronology or terminology; a path
  is validated edge by edge (`path_sound`); a genealogy confers no authority, and an operator is admitted only after
  its boundary-type and invariant-mutation tests.
-/

@[expose] public section

namespace GaiMua.Universe.Research

open Check Identity Universe

/-! ## §46.1, §46.2 -/

@[gaimua_req "GM-GRA-001"]
def laneOutput (s : Status) (independentEvidence : String) : J Unit :=
  req (within [.S] s || (s == .E && !independentEvidence.isEmpty)) "F-GRA-CEILING-EXCEEDED" "status"
    "lane output carries S at most without independent evidence under Chapter 27"

@[gaimua_req "GM-GRA-001"]
theorem laneOutput_sound (s : Status) (e : String) (h : laneOutput s e = .ok ()) : s = .E → e ≠ "" := by
  intro hs
  subst hs
  have := req_ok h
  simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_self_eq_true, Bool.true_and,
    Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rcases this with h1 | h1
  · exact absurd h1 (by decide)
  · simpa using h1

/-- A retrieved statement enters as candidate evidence with its locator; relevance establishes nothing more. -/
@[gaimua_req "GM-GRA-002"]
def admitRetrieved (locator : String) (asWhat : String) : J Unit := do
  req (!locator.isEmpty) "F-GRA-RELEVANCE-AS-TRUTH" "locator" "a retrieved statement carries its source locator"
  req (asWhat == "candidate-evidence") "F-GRA-RELEVANCE-AS-TRUTH" "admitted_as"
    s!"retrieval relevance does not establish {asWhat}"

/-! ## §46.3 Normalisation, coordinates, layers -/

/-- A normalisation: the retained original, the normalised text, and the policy. -/
@[gaimua_req "GM-GRA-003"]
def checkNormalisation (original : Option String) (normalised policy : String) : J Unit :=
  match original with
  | none => refuse "F-GRA-ORIGINAL-REPLACED" "retained_original_ref" "the source is retained unmodified beside its normalisation"
  | some o =>
    if policy == "NFC" then
      req (normalised == Unicode.nfc o) "F-GRA-NORMALISATION-ALTERS" "normalised"
        "the normalisation is not NFC of the original: it alters the text"
    else if policy == "PRESERVE" then
      req (normalised == o) "F-GRA-NORMALISATION-ALTERS" "normalised" "a preserved text is the original"
    else refuse "F-GRA-NORMALISATION-ALTERS" "policy"
      s!"{policy} is not admitted: a compatibility form folds mathematical symbols onto letters"

@[gaimua_req "GM-GRA-003"]
theorem normalisation_sound (o : Option String) (n p : String) (h : checkNormalisation o n p = .ok ()) :
    ∃ s, o = some s ∧ (n = Unicode.nfc s ∨ n = s) := by
  unfold checkNormalisation at h
  cases o with
  | none => simp [refuse] at h
  | some s =>
    simp only at h
    refine ⟨s, rfl, ?_⟩
    split at h
    · exact .inl (by simpa using req_ok h)
    · split at h
      · exact .inr (by simpa using req_ok h)
      · simp [refuse] at h

/-- A coordinate: a printed page label, or only a digital index. -/
inductive Coordinate where
  | printed (label : String)
  | digital (index : Nat)
  deriving DecidableEq, Repr

/-- An extracted statement carries a printed page of its witness, as the page table of the witness lists it. -/
@[gaimua_req "GM-GRA-004"]
def checkCoordinate (pageLabels : List String) : Coordinate → J Unit
  | .printed l => req (pageLabels.contains l) "F-GRA-COORDINATE-DIGITAL" "page"
      s!"{l} is not a printed page of the witness"
  | .digital _ => refuse "F-GRA-COORDINATE-DIGITAL" "page" "a digital coordinate is not recorded in place of a printed page"

@[gaimua_req "GM-GRA-004"]
theorem checkCoordinate_sound (ls : List String) (c : Coordinate) (h : checkCoordinate ls c = .ok ()) :
    ∃ l, c = .printed l ∧ l ∈ ls := by
  cases c with
  | printed l => exact ⟨l, rfl, List.contains_iff_mem.mp (req_ok h)⟩
  | digital i => simp [checkCoordinate, refuse] at h

def layerKinds : List String :=
  ["acquired-bytes", "rendering", "raw-extraction", "reviewed-transcription", "normalized-record", "interpretation"]

/-- A derived layer binds its parent (a layer earlier in the order), policy, producer, validation, uncertainty and loss. -/
@[gaimua_req "GM-GRA-009"]
def checkLayer (kind parentKind policy producer validation uncertainty loss : String) : J Unit := do
  req (layerKinds.contains kind && layerKinds.contains parentKind &&
      layerKinds.idxOf parentKind < layerKinds.idxOf kind) "F-GRA-LAYERS-COLLAPSED" "parent"
    s!"a {kind} binds a parent layer before it; one layer does not stand for another"
  req ([policy, producer, validation, uncertainty, loss].all (!·.isEmpty)) "F-GRA-LAYERS-COLLAPSED" "binding"
    "a derived layer binds its policy, producer, validation state, uncertainty and loss"

/-! ## §46.4, §46.6, §46.7 Ledgers, graphs, adjudication -/

inductive Ledger where
  | sourceFact | interpretation | laterRealisation | openQuestion
  deriving DecidableEq, Repr

def Ledger.ofTag? : String → Option Ledger
  | "source-fact" => some .sourceFact | "interpretation" => some .interpretation
  | "later-realisation" => some .laterRealisation | "open-question" => some .openQuestion | _ => none

/-- What an entry is: a fact present in a witness (verbatim or described), a reading resting on facts, a later
realisation, a question. The ledger it is recorded in must be its own. -/
@[gaimua_req "GM-GRA-005"]
def recordEntry (entryKind : Ledger) (ledger : Ledger) (supportingFacts : List String) : J Unit := do
  req (entryKind == ledger) "F-GRA-LEDGERS-MERGED" "ledger" "an entry of one ledger is not recorded in another"
  req (entryKind != .interpretation || !supportingFacts.isEmpty) "F-GRA-LEDGERS-MERGED" "supporting_facts"
    "an interpretation names the source facts it rests on"

@[gaimua_req "GM-GRA-005"]
theorem recordEntry_sound (k l : Ledger) (fs : List String) (h : recordEntry k l fs = .ok ()) : k = l := by
  unfold recordEntry at h
  simpa using (req_bind_ok h).1

def relations : List String := ["theorem-depends-on", "reformulates", "specializes", "generalizes"]

@[gaimua_req "GM-GRA-006"]
def checkEdge (relation : String) (ledger : Option Ledger) (effect : String) : J Unit := do
  req (relations.contains relation && ledger.isSome) "F-GRA-EDGE-UNTYPED" "relation"
    "a graph edge carries its relation type and the ledger of its assertion"
  req (effect == "None") "F-GRA-PATH-AS-PROOF" "conclusion_effect" "a graph edge has conclusion effect None"

/-- No mathematical conclusion is drawn from a path through the graph. -/
@[gaimua_req "GM-GRA-006"]
def concludeFromPath (edges : Nat) : J Unit :=
  refuse "F-GRA-PATH-AS-PROOF" "path" s!"a path of {edges} edges is a research instrument, not a proof"

@[gaimua_req "GM-GRA-006"]
theorem no_path_conclusion (n : Nat) : concludeFromPath n ≠ .ok () := by simp [concludeFromPath, refuse]

@[gaimua_req "GM-GRA-007"]
def corroborate (basis : String) : J Unit :=
  req (basis != "agreement-with-retrieved") "F-GRA-CORROBORATION-AS-EVIDENCE" "basis"
    "agreement between a computed result and a retrieved statement is evidence for neither"

/-- A disagreement between the lane and the engine is an input to the migration gate. -/
@[gaimua_req "GM-GRA-007"]
def disagreement (resolvedBy : String) : J Unit :=
  req (resolvedBy == "migration-gate") "F-GRA-LANE-ADJUDICATES" "resolution"
    "the lane does not resolve a disagreement; it is routed to the migration gate as an input"

/-! ## §46.5, §46.8 Events and lineage -/

structure Event where
  locators : List String
  before : String
  after : String
  signature : String
  method : String
  readings : Nat
  recordedAs : String
  destination : String
  deriving DecidableEq, Repr

@[gaimua_req "GM-GRA-010"]
def checkEvent (e : Event) : J Unit := do
  req (!e.locators.isEmpty && !e.before.isEmpty && !e.after.isEmpty && !e.signature.isEmpty && !e.method.isEmpty)
    "F-GRA-EVENT-UNBOUND" "bindings" "an operator event binds its locators, configurations, signature and method"
  req (e.readings ≤ 1 || e.recordedAs == "ambiguous") "F-GRA-EVENT-UNBOUND" "readings"
    "a span with several readings is recorded as ambiguous, not forced into one event"
  req (e.destination == "review-queue") "F-GRA-EVENT-UNBOUND" "destination"
    "an extracted event enters the review queue, not the research graph"

def lineageKinds : List String :=
  ["textual-descent", "mathematical-dependence", "analogy", "reuse-of-notation", "independent-rediscovery",
   "retrospective-reinterpretation"]

def inferredBases : List String := ["embedding-similarity", "graph-centrality", "chronology", "shared-terminology"]

structure LineageEdge where
  src : String
  tgt : String
  kind : String
  basis : String
  record : String
  deriving DecidableEq, Repr

@[gaimua_req "GM-GRA-011"]
def checkLineage (e : LineageEdge) : J Unit := do
  req (lineageKinds.contains e.kind) "F-GRA-LINEAGE-INFERRED" "kind"
    s!"{e.kind} is not a kind of descent; an untyped influenced edge is refused"
  req (!inferredBases.contains e.basis && !e.basis.isEmpty) "F-GRA-LINEAGE-INFERRED" "basis"
    s!"a required edge is not inferred from {e.basis}"
  req (!e.record.isEmpty) "F-GRA-LINEAGE-INFERRED" "record" "every genealogical relation has an immutable record"

/-- A source-to-descendant path: every edge passes, and adjacent endpoints agree. -/
@[gaimua_req "GM-GRA-011"]
def checkPath : List LineageEdge → J Unit
  | [] => .ok ()
  | [e] => checkLineage e
  | e :: f :: rest => do
    checkLineage e
    req (e.tgt == f.src) "F-GRA-LINEAGE-INFERRED" "path" "adjacent endpoints of a lineage path agree"
    checkPath (f :: rest)

@[gaimua_req "GM-GRA-011"]
theorem path_sound : ∀ (es : List LineageEdge), checkPath es = .ok () → ∀ e ∈ es, checkLineage e = .ok ()
  | [], _, e, he => by simp at he
  | [e'], h, e, he => by simp at he; subst he; exact h
  | e' :: f :: rest, h, e, he => by
    unfold checkPath at h
    cases h1 : checkLineage e' with
    | error x => rw [h1] at h; cases h
    | ok u =>
      rw [h1] at h
      simp only [bind, Except.bind] at h
      obtain ⟨_, h⟩ := req_bind_ok h
      rcases List.mem_cons.mp he with rfl | he
      · cases u; exact h1
      · exact path_sound (f :: rest) h e he

/-- An operator proposed by the lane is admitted only after its boundary-type and invariant-mutation tests; a
genealogy or a fork record is no evidence. -/
@[gaimua_req "GM-GRA-008"]
def admitOperator (testsRun : List String) (evidence : String) : J Unit := do
  req (testsRun.contains "boundary-type" && testsRun.contains "invariant-mutation") "F-GRA-LINEAGE-INFERRED" "tests"
    "an operator proposal passes the boundary-type and invariant-mutation tests before admission"
  req (evidence != "genealogy" && evidence != "fork-record") "F-GRA-LINEAGE-INFERRED" "evidence"
    "genealogy organizes research history; it does not manufacture mathematical authority"

end GaiMua.Universe.Research
