module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Discover.Promote

/-!
# The emergence layer and the Aha ledger (M4-7; M4-PLAN §1.7, §1.12; D44, D48, D50; `[GM-TGD-011]`, `[GM-TGD-012]`)

**The Aha ledger** (`[GM-TGD-011]`). An Aha event is a certified obstruction an accepted object removed. The ledger
admits an event only when (`admitEvent`):

* it names the digest of the obstruction and carries the kernel's accepting verdict on the removal;
* its type is one of three — `generated`, `invented`, `session` — and its attribution names the layer that made the
  creative step (L0–L8, the strategy layer, GMUS, GMLS, the invention loop, the conjecture pipeline, the local model,
  the session model);
* `session` and the session model go together: a proposal of the session model is a `session` event and nothing
  else, and a `session` event is the session model's (D48);
* an `invented` event removed a certified language gap (its certificate's digest), through an object the engine
  formed itself (a source other than the language), by the invention loop or GMLS;
* its novelty vector is the kept vector of its evidence (`GaiMua.Discover.Promote.assess`), and an event of the local
  model keeps no level above N1 (D50);
* its language layer `k` is at most the layer of its parent plus one, raised only by an invented event (a step
  `Lₖ → Lₖ₊₁` is a language leap);
* its parent, when it has one, is an earlier event of the ledger: the ledger is a DAG (`dag_acyclic`).

The system's emergence counts `generated` and `invented` apart and never counts `session` (`systemCounts`,
`session_not_counted`).

**The emergence layer** (`[GM-TGD-012]`). The session model is called only when the generation space and the
stand-in space are exhausted while a certified obstruction persists for `k` consecutive rounds, or the reward has
stagnated for `k` rounds (`trigger`, `trigger_sound`); its proposals are typed candidates recorded before they are
judged, and judged as every other proposal.
-/

@[expose] public section

namespace GaiMua.Discover.Aha

open Check Identity Universe Promote

def types : List String := ["generated", "invented", "session"]

def layers : List String :=
  ["L0", "L1", "L2", "L3", "L4", "L5", "L6", "L7", "L8", "strategy", "GMUS", "GMLS", "invention-loop",
   "conjecture-pipeline", "local-model", "session-model"]

/-- One Aha event, as recorded. -/
structure Event where
  id : String
  type : String
  obstruction : String
  kind : String
  verdict : String
  source : String
  attribution : String
  claimed : List Level
  layer : Nat
  gapCertificate : String
  parent : String

/-- The kept novelty vector of an event. -/
def levels (ev : Evidence) (e : Event) : List Level := assess ev e.claimed

/-- `[GM-TGD-011]`: an event offered to the ledger. `prior` are the earlier events (identifier, language layer). -/
@[gaimua_req "GM-TGD-011"]
def admitEvent (prior : List (String × Nat)) (ev : Evidence) (e : Event) : J (List Level) := do
  req (Check.isDigest e.obstruction && e.verdict == "Success") "F-TGD-AHA-UNGROUNDED" "event"
    "an Aha event names the certified obstruction it removed and carries the kernel's accepting verdict"
  req (types.contains e.type && layers.contains e.attribution) "F-TGD-AHA-MIXED" "type"
    "an event is generated, invented or session, attributed to the layer that made the creative step"
  req ((e.type == "session") == (e.attribution == "session-model")) "F-TGD-ATTRIBUTION" "attribution"
    "a session-model proposal is a session event, and only the session model's events are session events"
  req (e.type != "invented" || (e.kind == "language-gap" && Check.isDigest e.gapCertificate &&
    !["language", "seed"].contains e.source && ["invention-loop", "GMLS"].contains e.attribution))
    "F-TGD-AHA-MIXED" "invented"
    "an invented event removed a certified language gap through an object the engine formed itself"
  req (e.attribution != "local-model" || (levels ev e).all (·.idx ≤ 1)) "F-TGD-ATTRIBUTION" "local-model"
    "the local model is a local prover: its receipts count at most N1, never as the engine's emergence"
  req (!(prior.map (·.1)).contains e.id) "F-TGD-AHA-UNGROUNDED" "id" "an event is recorded once"
  -- the parent's layer; a root event's parent layer is the base language, layer 0
  match (if e.parent == "" then some 0 else prior.lookup e.parent) with
  | none => refuse "F-TGD-LINEAGE-CYCLE" "parent" "a parent is an earlier event of the ledger"
  | some k =>
    req (decide (e.layer ≤ k + (if e.type == "invented" then 1 else 0))) "F-TGD-AHA-LAYER" "layer"
      "the language layer rises by one, and only through an invented event"
    pure (levels ev e)

/-- **What the ledger guarantees.** An admitted event removed a certified obstruction with the kernel's verdict; it is
a session event exactly when the session model made it; an invented event closed a certified language gap; its
parent is an earlier event. -/
@[gaimua_req "GM-TGD-011"]
theorem admitEvent_sound {pr : List (String × Nat)} {ev : Evidence} {e : Event} {r : List Level}
    (h : admitEvent pr ev e = .ok r) :
    Check.isDigest e.obstruction = true ∧ e.verdict = "Success" ∧ ((e.type == "session") = (e.attribution == "session-model"))
      ∧ (e.type = "invented" → e.kind = "language-gap" ∧ Check.isDigest e.gapCertificate = true) ∧
      (e.parent ≠ "" → (pr.lookup e.parent).isSome) := by
  unfold admitEvent at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨h3, h⟩ := req_bind_ok h
  obtain ⟨h4, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  refine ⟨h1.1, h1.2, by simpa using h3, ?_, ?_⟩
  · intro hi
    simp only [hi, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h4
    exact ⟨h4.1.1.1, h4.1.1.2⟩
  · intro hp
    have hne : (e.parent == "") = false := by simpa using hp
    rw [hne] at h
    simp only [Bool.false_eq_true, ite_false] at h
    cases hl : pr.lookup e.parent with
    | none => rw [hl] at h; cases h
    | some k => rfl

/-- The ledger as admitted: each event with its language layer. -/
def ledger : List (String × Nat) → List (Evidence × Event) → J (List (String × Nat))
  | acc, [] => pure acc
  | acc, (ev, e) :: rest => do
    let _ ← admitEvent acc ev e
    ledger (acc ++ [(e.id, e.layer)]) rest

/-- The lineage edges of a ledger (parent → event), ranked by position. -/
def edges (es : List Event) : List Language.Cycle.JEdge :=
  es.filterMap fun e => if e.parent == "" then none else some ⟨e.parent, e.id⟩

def rank (es : List Event) : List (String × Nat) := (es.map (·.id)).zipIdx

/-- `[GM-TGD-011]`: the DAG of a ledger, checked by the rank witness of Chapter 55. -/
@[gaimua_req "GM-TGD-011"]
def dag (es : List Event) : J Unit :=
  req (Language.Cycle.rankWitness (rank es) (edges es)) "F-TGD-LINEAGE-CYCLE" "lineage"
    "every parent precedes its event; the Aha ledger is a DAG and replays along its lineage"

/-- **The Aha ledger is a DAG.** -/
@[gaimua_req "GM-TGD-011"]
theorem dag_acyclic {es : List Event} (h : dag es = .ok ()) (a : String) : ¬ Language.Cycle.Path (edges es) a a :=
  Language.Cycle.rank_acyclic (req_ok h) a

/-- The system's counts: generated and invented apart; session events are never counted. -/
def systemCounts (es : List Event) : Nat × Nat :=
  ((es.filter (·.type == "generated")).length, (es.filter (·.type == "invented")).length)

/-- **Session events are not the system's emergence** (D48). Adding a session event changes no system count. -/
@[gaimua_req "GM-TGD-011"]
theorem session_not_counted (es : List Event) (e : Event) (h : e.type = "session") :
    systemCounts (es ++ [e]) = systemCounts es := by
  simp [systemCounts, List.filter_append, h]

/-! ## The emergence layer -/

/-- One round of a campaign, as the trigger reads it. -/
structure Round where
  generationExhausted : Bool
  standInsExhausted : Bool
  certifiedObstruction : Bool
  rewardImproved : Bool

/-- The last `k` rounds all satisfy `p`. -/
def lastAll (k : Nat) (rs : List Round) (p : Round → Bool) : Bool :=
  decide (k ≤ rs.length) && 0 < k && ((rs.drop (rs.length - k)).all p)

/-- `[GM-TGD-012]`: whether the emergence layer may be called. -/
@[gaimua_req "GM-TGD-012"]
def trigger (k : Nat) (rs : List Round) : J String := do
  let stuck := lastAll k rs fun r => r.generationExhausted && r.standInsExhausted && r.certifiedObstruction
  let stagnant := lastAll k rs fun r => !r.rewardImproved
  req (stuck || stagnant) "F-TGD-EMERGENCE-UNTRIGGERED" "trigger"
    "the session model is called only when both spaces are exhausted under a certified obstruction for k rounds, or the reward stagnates for k rounds"
  pure (if stuck then "exhausted" else "stagnant")

/-- **The trigger is earned.** An accepted call follows `k ≥ 1` rounds that were all stuck or all stagnant. -/
@[gaimua_req "GM-TGD-012"]
theorem trigger_sound {k : Nat} {rs : List Round} {s : String} (h : trigger k rs = .ok s) :
    lastAll k rs (fun r => r.generationExhausted && r.standInsExhausted && r.certifiedObstruction) = true ∨
      lastAll k rs (fun r => !r.rewardImproved) = true := by
  unfold trigger at h
  obtain ⟨h1, -⟩ := req_bind_ok h
  simpa using h1

def proposalKinds : List String :=
  ["operator", "stand-in", "skeleton", "stalk-invariant", "topology", "world", "scoped-conjecture"]

/-- `[GM-TGD-012]`: a session-model proposal, recorded before it is judged (GM-PRP-003). -/
@[gaimua_req "GM-TGD-012"]
def proposal (kind model promptDigest replyDigest : String) (recordedBeforeJudgment judgedByKernel : Bool) : J Unit := do
  req (proposalKinds.contains kind) "F-TGD-EMERGENCE-UNTRIGGERED" "kind" "a proposal is a typed candidate"
  req (!model.isEmpty && Check.isDigest promptDigest && Check.isDigest replyDigest && recordedBeforeJudgment)
    "F-PRP-PROPOSAL-UNRECORDED" "record" "the model, the prompt and reply digests are recorded before judgment"
  req judgedByKernel "F-GAT-EVIDENCE-ABSENT" "judgment" "a proposal is judged by the kernel like every other"

/-! ## Controls (decided by the kernel) -/

def code {α : Type} : J α → String
  | .error r => r.code
  | .ok _ => ""

def d64 : String := "0000000000000000000000000000000000000000000000000000000000000000"

def gen : Event := ⟨"e1", "generated", d64, "span", "Success", "language", "L5", [.n1], 0, "", ""⟩
def inv : Event := ⟨"e2", "invented", d64, "language-gap", "Success", "r3op0", "invention-loop", [.n3], 1, d64, "e1"⟩
def ses : Event := ⟨"e3", "session", d64, "span", "Success", "session", "session-model", [], 0, "", ""⟩
def evN1 : Evidence := { term := "t", removedObstruction := d64 }
def evN3 : Evidence := { languageGap := d64, acceptance := true }

def stuck : Round := ⟨true, true, true, true⟩
def flat : Round := ⟨false, false, true, false⟩
def moving : Round := ⟨false, false, true, true⟩

/-- Refusals and acceptances of the ledger and the trigger. -/
@[gaimua_req "GM-TGD-011" "GM-TGD-012"]
theorem controls :
    code (admitEvent [] evN1 gen) = "" ∧
    code (admitEvent [("e1", 0)] evN3 inv) = "" ∧
    code (admitEvent [] {} ses) = "" ∧
    code (admitEvent [] evN1 { gen with verdict := "Unknown" }) = "F-TGD-AHA-UNGROUNDED" ∧
    code (admitEvent [] evN1 { gen with attribution := "session-model" }) = "F-TGD-ATTRIBUTION" ∧
    code (admitEvent [] {} { ses with attribution := "L5" }) = "F-TGD-ATTRIBUTION" ∧
    code (admitEvent [("e1", 0)] evN3 { inv with source := "language" }) = "F-TGD-AHA-MIXED" ∧
    code (admitEvent [("e1", 0)] evN3 { inv with gapCertificate := "" }) = "F-TGD-AHA-MIXED" ∧
    code (admitEvent [("e1", 0)] evN3 { inv with type := "generated", attribution := "local-model" })
      = "F-TGD-ATTRIBUTION" ∧
    code (admitEvent [] evN3 inv) = "F-TGD-LINEAGE-CYCLE" ∧
    code (admitEvent [("e1", 0)] evN3 { inv with layer := 2 }) = "F-TGD-AHA-LAYER" ∧
    code (admitEvent [("e1", 0)] evN1 { gen with id := "e4", parent := "e1", layer := 1 }) = "F-TGD-AHA-LAYER" ∧
    code (admitEvent [("e1", 0)] evN1 gen) = "F-TGD-AHA-UNGROUNDED" ∧
    code (dag [{ gen with parent := "e2" }, inv]) = "F-TGD-LINEAGE-CYCLE" ∧
    code (dag [gen, inv, ses]) = "" ∧
    systemCounts [gen, inv, ses] = (1, 1) ∧
    code (trigger 2 [moving, stuck, stuck]) = "" ∧
    code (trigger 2 [flat, flat]) = "" ∧
    code (trigger 2 [stuck, moving]) = "F-TGD-EMERGENCE-UNTRIGGERED" ∧
    code (trigger 0 []) = "F-TGD-EMERGENCE-UNTRIGGERED" ∧
    code (proposal "operator" "session-model" d64 d64 true true) = "" ∧
    code (proposal "operator" "session-model" d64 d64 false true) = "F-PRP-PROPOSAL-UNRECORDED" ∧
    code (proposal "verdict" "session-model" d64 d64 true true) = "F-TGD-EMERGENCE-UNTRIGGERED" := by
  decide +kernel

end GaiMua.Discover.Aha
