import GaiMua.Engine.Server.Judge
import GaiMua.Engine.Server.JudgePromote
import GaiMua.Core.Discover.Aha

/-!
# The `judge` routes of the emergence layer and the Aha ledger (M4-7): `aha_*`

* `aha_admit`: one event against the earlier events of the ledger (`GaiMua.Discover.Aha.admitEvent`), returning its
  kept novelty vector;
* `aha_ledger`: a whole ledger replayed event by event, then its DAG (`ledger`, `dag`, `dag_acyclic`), with the
  system's counts — generated and invented apart, session never counted (`systemCounts`, `session_not_counted`);
* `aha_trigger`: whether the session model may be called (`trigger`, `trigger_sound`);
* `aha_proposal`: a session-model proposal's record (`proposal`).
-/

namespace GaiMua.JudgeAha

open GaiMua.Judge GaiMua.JudgeTopos GaiMua.Check GaiMua.Identity GaiMua.Discover.Aha

def fld (p : Json) (k : String) : Json := (p.get? k).getD .null

def ofJ {α : Type} (r : J α) (ok : α → Json) : Json :=
  match r with
  | .ok v => ok v
  | .error e => reject e.code e.field e.detail

def eventOf? (j : Json) : Option Event := do
  pure ⟨str j "id", str j "type", str j "obstruction", str j "kind", str j "verdict", str j "source",
    str j "attribution", ← JudgePromote.levelsOf? (fld j "claimed"), ((j.getInt? "layer").getD 0).toNat,
    str j "gap_certificate", str j "parent"⟩

def priorOf (j : Json) : List (String × Nat) :=
  (arrOf j).map fun e => (str e "id", ((e.getInt? "layer").getD 0).toNat)

def roundOf (j : Json) : Round :=
  ⟨bool j "generation_exhausted", bool j "stand_ins_exhausted", bool j "certified_obstruction",
    bool j "reward_improved"⟩

def malformed : Json := reject "F-TGD-AHA-UNGROUNDED" "event" "the event does not parse"

def route? (p : Json) : Option Json :=
  match str p "judgment" with
  | "aha_admit" => some (match eventOf? (fld p "event") with
      | some e => ofJ (admitEvent (priorOf (fld p "prior")) (JudgePromote.evidenceOf (fld p "evidence")) e) fun ls =>
          value (.obj [("novelty", JudgePromote.levelsJ ls), ("top", match GaiMua.Discover.Promote.top ls with
            | some l => .str l.name | none => .null), ("decided_by", .str "GaiMua.Discover.Aha.admitEvent_sound")])
      | none => malformed)
  | "aha_ledger" => some (match (arrOf (fld p "events")).mapM (fun j => do
        pure (JudgePromote.evidenceOf (fld j "evidence"), ← eventOf? (fld j "event"))) with
      | some evs => ofJ (ledger [] evs) fun _ => ofJ (dag (evs.map (·.2))) fun _ =>
          let (g, i) := systemCounts (evs.map (·.2))
          value (.obj [("events", .int evs.length), ("generated", .int g), ("invented", .int i),
            ("session", .int (evs.filter (·.2.type == "session")).length),
            ("reading", .str "the system's emergence counts generated and invented apart; session is never counted"),
            ("decided_by", .str "GaiMua.Discover.Aha.dag_acyclic, session_not_counted")])
      | none => malformed)
  | "aha_trigger" => some (ofJ (trigger (nat p "k") ((arrOf (fld p "rounds")).map roundOf)) fun r =>
      value (.obj [("trigger", .str r), ("decided_by", .str "GaiMua.Discover.Aha.trigger_sound")]))
  | "aha_proposal" => some (ofJ (proposal (str p "kind") (str p "model") (str p "prompt_digest") (str p "reply_digest")
      (bool p "recorded_before_judgment") (bool p "judged_by_kernel")) fun _ => success)
  | _ => none

def judgments : List String := ["aha_admit", "aha_ledger", "aha_trigger", "aha_proposal"]

end GaiMua.JudgeAha
