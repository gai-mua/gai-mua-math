import GaiMua.Engine.Server.JudgeAurora
import GaiMua.Core.Language.Cycle

/-!
# The `judge` method for the coupled rising-sea cycle (Chapter 55)

* `cyc_*` — the clauses of Chapter 55 (`GaiMua.Language.Cycle`). `cyc_rank` checks the acyclicity witness of a
  manifest (`rank_acyclic`); `cyc_probe` checks the threaded route from a deficit to a world probe
  (`requestProbe_sound`); `cyc_exit` checks a campaign exit (`checkExit_sound`); `cyc_target` returns the target
  identity digest over statement, binders, quantifiers and assumptions.
-/

namespace GaiMua.JudgeCycle

open Judge JudgeUniverse JudgeTre Language.Cycle

def rankOf' (j : Json) : List (String × Nat) := match j with
  | .obj kvs => kvs.filterMap fun (k, v) => match v with | .int i => some (k, i.toNat) | _ => none
  | _ => []

def edgesOf (j : Json) : List JEdge :=
  ((j.getArr? "edges").getD []).map fun e => ⟨str e "src", str e "tgt"⟩

def subjectOf? (j : Json) : Option Subject :=
  match j.getStr? "world", j.getStr? "language" with
  | some r, none => some (.world r)
  | none, some r => some (.language r)
  | _, _ => none

def directionOf? : String → Option Direction
  | "WorldToLanguage" => some .worldToLanguage
  | "LanguageToWorld" => some .languageToWorld
  | _ => none

def envelopeOf? (j : Json) : Option Envelope := do
  pure ⟨str j "id", ← directionOf? (str j "direction"), ← (j.get? "producer").bind subjectOf?,
    ← (j.get? "consumer").bind subjectOf?, boolOf j "epochs_fresh", str j "closure", str j "idempotency", str j "manifest"⟩

def judgmentOf? (j : Json) : Option Judgment := do
  pure ⟨← CausalClass.ofTag? (str j "class"), strs j "evidence", strs j "excluded", strs j "confounders", str j "effect",
    str j "reviewer_principal", str j "proposer_principal"⟩

def chainOf? (p : Json) : Option Chain := do
  let deficit := match p.get? "deficit" with
    | some d => (judgmentOf? (sub d "judgment")).map fun j => (str d "id", j)
    | none => none
  let disp := (p.get? "disposition").map fun d => (str d "for", str d "state", boolOf d "fresh")
  pure ⟨deficit, (p.get? "return_envelope").bind envelopeOf?, disp, p.getStr? "feedback", str p "target",
    str p "current_target"⟩

def campaignOf (j : Json) : Campaign :=
  ⟨str j "question", strs j "stages", strs j "open_descendants", boolOf j "forward_closure", str j "replay_address",
    pairsOf ((j.get? "premises").getD .null) "from" "to", str j "exit"⟩

def expectedKind? : String → Option SubjectKind
  | "world" => some .world
  | "language" => some .language
  | _ => none

def route55? (p : Json) : Option Json :=
  match str p "judgment" with
  | "cyc_rank" => some (let rk := rankOf' (sub p "rank")
      match ofJ (checkRank rk (edgesOf p)) with
      | .obj (("tag", .str "Success") :: _) => ofJ (checkChains rk)
      | r => r)
  | "cyc_authority" => some (ofJ (claimAuthority (edgesOf p) (str p "role") (str p "subject") (str p "basis")))
  | "cyc_manifest" => some (ofJ (checkManifest (natOf p "frozen_at") (natOf p "first_transfer") (strs p "fields")
      (strs p "amended")))
  | "cyc_consume" => some (match expectedKind? (str p "expected"), (p.get? "subject").bind subjectOf? with
    | some k, some s => match consume k s with
      | some r => value (.obj [("ref", .str r)])
      | none => reject "F-CYC-SUBJECT-KIND" "subject" s!"a {str p "expected"} reference is required; the subject is of the other kind"
    | _, _ => unknownInput "subject")
  | "cyc_envelope" => some (match envelopeOf? (sub p "envelope") with
    | some e => ofJ (checkEnvelope e (str p "disposition_concerns"))
    | none => reject "F-CYC-SUBJECT-KIND" "envelope" "the envelope names both subjects in their tagged variants and its direction")
  | "cyc_evidence" => some (match envelopeOf? (sub p "envelope") with
    | some e => ofJ (checkEvidence e (strs p "omitted_producer_fields") (strs p "consumer_filled"))
    | none => unknownInput "envelope")
  | "cyc_return" => some (match envelopeOf? (sub p "forward"), envelopeOf? (sub p "return") with
    | some f, some r => ofJ (returnDisposition f r (str p "disposition_for"))
    | _, _ => unknownInput "envelope")
  | "cyc_complete" => some (ofJ (completeTransfer (str p "effect")))
  | "cyc_resolve" => some (match (p.get? "subject").bind subjectOf? with
    | some s => ofJ (resolveSubject (strs p "registry") s (str p "basis"))
    | none => unknownInput "subject")
  | "cyc_validator" => some (ofJ (validatorAuthority (str p "source") (boolOf p "grant")))
  | "cyc_agreement" => some (ofJ (claimFromAgreement (str p "basis") (str p "claim")))
  | "cyc_profiles" => some (ofJ (reportProfiles (strs p "profiles") (strs p "composed_by")))
  | "cyc_stage" => some (ofJ (citeVerdict (str p "from_stage") (str p "for_stage")))
  | "cyc_fragment" => some (ofJ (projectFragment (boolOf p "accepted") (boolOf p "activates")))
  | "cyc_causal" => some (match judgmentOf? (sub p "causal") with
    | some j => ofJ (checkCausal j (boolOf p "independent_evidence") (p.getStr? "overridden_by"))
    | none => unknownInput "class")
  | "cyc_probe" => some (match chainOf? p with
    | some c => ofJ (requestProbe c)
    | none => unknownInput "chain")
  | "cyc_freeze" => some (ofJ (freeze (pairsOf ((p.get? "records").getD .null) "kind" "actor")))
  | "cyc_intervene" => some (ofJ (intervene (strs p "fields") (str p "effect_kind") (strs p "prohibited")
      (boolOf p "via_carrier")))
  | "cyc_target" => some (value (.obj [("target_id", .str (targetId (str p "statement") (strs p "binders")
      (strs p "quantifiers") (strs p "assumptions")))]))
  | "cyc_approve" => some (ofJ (applyApproval (str p "reviewed") (str p "applied")))
  | "cyc_waive" => some (ofJ (waive (str p "rule") (strs p "fields")))
  | "cyc_exit" => some (ofJ (checkExit (campaignOf (sub p "campaign"))))
  | _ => none

def judgments : List String :=
  ["cyc_rank", "cyc_authority", "cyc_manifest", "cyc_consume", "cyc_envelope", "cyc_evidence", "cyc_return",
   "cyc_complete", "cyc_resolve", "cyc_validator", "cyc_agreement", "cyc_profiles", "cyc_stage", "cyc_fragment",
   "cyc_causal", "cyc_probe", "cyc_freeze", "cyc_intervene", "cyc_target", "cyc_approve", "cyc_waive", "cyc_exit"]

def routeAll (p : Json) (kernelHash : String) (authorities : List String) : Json :=
  (route55? p).getD (JudgeAurora.routeAll p kernelHash authorities)

end GaiMua.JudgeCycle
