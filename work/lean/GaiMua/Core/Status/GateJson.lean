module

public import GaiMua.Core.Status.Gate
public import GaiMua.Core.Bytes.Json

/-!
# The wire form of a gate request (Chapter 27)

The reader from the JSON the orchestrator sends to the structures the gate decides on. It is on the trusted path:
a malformed request is refused here, before the gate, with the failure of the gate step it would have reached; it
is never repaired.

    policy   {policy_id, epoch, rules: [{from, to, requires: [kind]}]}         (or null: no policy in force)
    request  {subject, subject_digest, subject_producer, from, to, epoch, binding_failure (string or null),
              use_scope: [s], closure_complete, closure: [{ref, status, quarantined}],
              authorisation: {principal_kind, digest, signature_verified} or null}
    evidence [{kind, producer, epoch, separated: {dimension: bool}, attested_by, covered_scope: [s]}]
-/

@[expose] public section

namespace GaiMua.GateJson

open Gate

abbrev R := Except (String × String)

def str (j : Json) (k : String) : R String :=
  match j.get? k with
  | some (.str s) => .ok s
  | _ => .error ("F-GAT-EVIDENCE-ABSENT", s!"'{k}' must be a string")

def nat (j : Json) (k : String) : R Nat :=
  match j.get? k with
  | some (.int i) => if i ≥ 0 then .ok i.toNat else .error ("F-GAT-EVIDENCE-ABSENT", s!"'{k}' must be a natural number")
  | _ => .error ("F-GAT-EVIDENCE-ABSENT", s!"'{k}' must be a natural number")

def bool (j : Json) (k : String) : R Bool :=
  match j.get? k with
  | some (.bool b) => .ok b
  | _ => .error ("F-GAT-EVIDENCE-ABSENT", s!"'{k}' must be a boolean")

def strs (j : Json) (k : String) : R (List String) :=
  match j.get? k with
  | some (.arr xs) => xs.mapM fun
      | .str s => .ok s
      | _ => .error ("F-GAT-EVIDENCE-ABSENT", s!"'{k}' must be a list of strings")
  | _ => .error ("F-GAT-EVIDENCE-ABSENT", s!"'{k}' must be a list of strings")

def arr (j : Json) (k : String) : R (List Json) :=
  match j.get? k with
  | some (.arr xs) => .ok xs
  | _ => .error ("F-GAT-EVIDENCE-ABSENT", s!"'{k}' must be a list")

def status (j : Json) (k : String) : R Status := do
  Status.ofWire (← str j k)

def rule (j : Json) : R Rule := do
  pure ⟨← status j "from", ← status j "to", ← strs j "requires"⟩

def policy (j : Json) : R (Option Policy) :=
  match j with
  | .null => .ok none
  | _ => do
    let rules ← (← arr j "rules").mapM rule
    pure (some ⟨← str j "policy_id", ← nat j "epoch", rules⟩)

def dependency (j : Json) : R Dependency := do
  pure ⟨← str j "ref", ← status j "status", ← bool j "quarantined"⟩

def authorisation (j : Json) : R (Option Authorisation) :=
  match j.get? "authorisation" with
  | none | some .null => .ok none
  | some a => do pure (some ⟨← str a "principal_kind", ← str a "digest", ← bool a "signature_verified"⟩)

def request (j : Json) : R Request := do
  let bf : Option String := match j.get? "binding_failure" with
    | some (.str s) => some s
    | _ => none
  let closure ← (← arr j "closure").mapM dependency
  pure ⟨← str j "subject", ← str j "subject_digest", ← str j "subject_producer", ← status j "from", ← status j "to",
    ← nat j "epoch", bf, ← strs j "use_scope", ← bool j "closure_complete", closure, ← authorisation j⟩

def separated (j : Json) : List (String × Bool) :=
  match j.get? "separated" with
  | some (.obj kvs) => kvs.filterMap fun
      | (k, .bool b) => some (k, b)
      | _ => none
  | _ => []

def evidence (j : Json) : R Evidence := do
  pure ⟨← str j "kind", ← str j "producer", ← nat j "epoch", separated j, ← str j "attested_by", ← strs j "covered_scope"⟩

def decisionJson (d : Decision) (req : Request) : Json :=
  match d with
  | .granted r b => .obj [("tag", .str "Success"), ("value", .obj [("decision", .str "Granted"),
      ("from", .str r.fromStatus.toWire), ("to", .str r.toStatus.toWire), ("bound", .str b.toWire),
      ("requires", .arr (r.requires.map Json.str)), ("subject", .str req.subject),
      ("subject_digest", .str req.subjectDigest)])]
  | .refused s c dt => .obj [("tag", .str "Rejection"), ("code", .str c), ("step", .str s), ("detail", .str dt)]
  | .deferred why => .obj [("tag", .str "Unknown"), ("reason", .str s!"Deferred: {why}")]

/-- Read the three parts and decide. -/
@[gaimua_req "GM-PRM-012" "GM-PRM-015" "GM-PRM-017"]
def decideJson (pol req evs : Json) : Json :=
  match (do
      let p ← policy pol
      let r ← request req
      let es ← match evs with
        | .arr xs => xs.mapM evidence
        | _ => .error ("F-GAT-EVIDENCE-ABSENT", "the evidence is a list")
      pure (p, r, es) : R _) with
  | .ok (p, r, es) => decisionJson (Gate.decide p r es) r
  | .error (c, d) => .obj [("tag", .str "Rejection"), ("code", .str c), ("step", .str "0"), ("detail", .str d)]

end GaiMua.GateJson
