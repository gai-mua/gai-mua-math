module

public import GaiMua.Core.Licence.Engine
public import GaiMua.Core.Artifact.Shapes
public import GaiMua.Core.Authority.Ed25519
public import GaiMua.Core.Bytes.Frame

/-!
# Discharge by receipt (D31, M2.5-1)

A licensed move needs its hypotheses discharged, and a hypothesis is discharged by a receipt the kernel checks,
not by a name the caller lists. A receipt is a content-addressed JSON record

    {receipt_id, kind, obligation, subject, target, epoch, payload}

whose identity is the digest of the rest (`GAI-MUA/JCS/EVIDENCE-PACKAGE/v1`, schema
`gaimua.discharge-receipt/v1`), recomputed here. It is bound to the rule it discharges (`subject`), the claim's
target digest and the epoch of the request; its `kind` must be one of the classes the obligation registry admits
for the obligation; and its payload must verify:

* `record` — the record carries the obligation's field, non-null;
* `certificate` — the named judgment is one the registry lists for the obligation, and re-running it (with the
  registry's fixed parameters over the supplied ones) succeeds;
* `proof` — the statement and proof were re-checked by the kernel in this request (elaboration, kernel replay,
  admitted axioms), and an authority attests, by a signature over the obligation, the statement digest, the
  target and the epoch, that the statement is the obligation (target fidelity is not the producer's to judge);
* `citation` — a theorem card of the registry (the `TheoremCard` shape, signed by an authority over its digest),
  with a receipt for every hypothesis of the card, each checked in turn (to a fixed depth);
* `authority` — a decision signed, over the subject, obligation, target and epoch, by a key pinned when the kernel
  started.

`grantReceipts_ok` is the guarantee: a move is admitted only when it is not a prohibition and every hypothesis has
a receipt that passes. The two capabilities that need the kernel's environment — re-checking a proof and re-running
a judgment — are parameters (`Oracles`), supplied by the kernel service; the authority keys are part of the
kernel's pinned environment.
-/

@[expose] public section

namespace GaiMua.Licence

open Check

inductive Kind where
  | record | certificate | proof | citation | authority
  deriving DecidableEq, Repr

def Kind.ofWire : String → Option Kind
  | "record" => some .record | "certificate" => some .certificate | "proof" => some .proof
  | "citation" => some .citation | "authority" => some .authority | _ => none

/-- An entry of the obligation registry: the classes that discharge it and the checker judgments, with their fixed
parameters, that count as its certificates. -/
structure Obligation where
  name : String
  classes : List Kind
  certificates : List (String × List (String × Json))

/-- What the kernel service supplies. -/
structure Oracles where
  /-- the SHA-256 (hex) of every statement re-checked successfully in this request -/
  proven : List String
  /-- re-run a judgment of the router on its parameters; the result's `outcome` -/
  rerun : Json → Json
  /-- the pinned authority public keys -/
  authorities : List ByteArray

abbrev R := Except (String × String)

def field (j : Json) (k : String) : Json := (j.get? k).getD .null
def text (j : Json) (k : String) : String := (j.getStr? k).getD ""
def hexBytes (s : String) : ByteArray := (Hex.decode s).getD ByteArray.empty
def sha (s : String) : String := Hex.encode (Sha256.hash s.toUTF8)

def bodyOf (j : Json) : Json :=
  match j with
  | .obj kvs => .obj (kvs.filter (·.1 != "receipt_id"))
  | other => other

/-- The identity of a receipt: the digest of everything but its identity. -/
def receiptId (j : Json) : String :=
  match Frame.jcsDigest "GAI-MUA/JCS/EVIDENCE-PACKAGE/v1" "gaimua.discharge-receipt/v1" (bodyOf j) with
  | .ok d => d.hex
  | .error e => "unavailable:" ++ e.code

def snake (s : String) : String := s.map fun c => if c == '-' then '_' else c

/-- A signature by a pinned key over `msg`. -/
def signedByAuthority (O : Oracles) (sig : Json) (msg : String) : Bool :=
  let key := hexBytes (text sig "key")
  O.authorities.any (· == key) && Ed25519.verify key msg.toUTF8 (hexBytes (text sig "signature"))

def decisionMessage (subject obligation target epoch : String) : String :=
  s!"GAI-MUA/AUTHORITY-DECISION/v1|{subject}|{obligation}|{target}|{epoch}"

def fidelityMessage (obligation statementSha target epoch : String) : String :=
  s!"GAI-MUA/TARGET-FIDELITY/v1|{obligation}|{statementSha}|{target}|{epoch}"

def cardMessage (cardSha : String) : String := s!"GAI-MUA/THEOREM-REGISTRY/v1|{cardSha}"

def lookupOb (reg : List Obligation) (h : String) : Obligation :=
  (reg.find? (·.name == h)).getD ⟨h, [.proof, .citation, .authority], []⟩

def merge (supplied : Json) (fixed : List (String × Json)) : Json :=
  match supplied with
  | .obj kvs => .obj (kvs.filter (fun kv => (fixed.lookup kv.1).isNone) ++ fixed)
  | _ => .obj fixed

def isSuccess (o : Json) : Bool := o.getStr? "tag" == some "Success"

def need (b : Bool) (code detail : String) : R Unit := if b then .ok () else .error (code, detail)

/-- The binding of a receipt: identity recomputed, rule, obligation, target and epoch, and an admitted class. -/
def binding (reg : List Obligation) (subject h target epoch : String) (j : Json) : R Kind := do
  need (j.getStr? "receipt_id" == some (receiptId j)) "F-RCP-IDENTIFIER-INEXACT"
    "the receipt identity is not the digest of its content"
  need (text j "subject" == subject) "F-RCP-USE-WITHOUT-BINDING" s!"the receipt is for {text j "subject"}, not for {subject}"
  need (text j "obligation" == h) "F-RCP-USE-WITHOUT-BINDING" s!"the receipt discharges {text j "obligation"}, not {h}"
  need (text j "target" == target) "F-RCP-USE-WITHOUT-BINDING" "the receipt is bound to another target"
  need (text j "epoch" == epoch) "F-RCP-USE-WITHOUT-BINDING" "the receipt is bound to another epoch"
  match Kind.ofWire (text j "kind") with
  | none => .error ("F-RCP-FIELD-ABSENT", "the receipt kind is not one of the five classes")
  | some k =>
    if (lookupOb reg h).classes.contains k then .ok k
    else .error ("F-RCP-USE-WITHOUT-BINDING", s!"a {text j "kind"} receipt does not discharge {h}")

/-- The evidence of a receipt of kind `k`, with `fuel` levels left for the hypotheses of a citation. -/
def evidence (O : Oracles) (reg : List Obligation) (subject target epoch : String) :
    Nat → String → Kind → Json → R Unit
  | _, h, .record, j =>
    match (field j "payload").get? "record" with
    | some r =>
      let present := match r.get? (snake h) with
        | some .null => false
        | some _ => true
        | none => false
      need present "F-RCP-FIELD-ABSENT" s!"the record carries no {snake h}"
    | none => .error ("F-RCP-FIELD-ABSENT", "a record receipt carries its record")
  | _, h, .certificate, j =>
    let pl := field j "payload"
    match (lookupOb reg h).certificates.lookup (text pl "judgment") with
    | none => .error ("F-RCP-USE-WITHOUT-BINDING", s!"{text pl "judgment"} is not a certificate of {h}")
    | some fixed =>
      let params := merge (field pl "params") ((("judgment", Json.str (text pl "judgment")) :: fixed))
      need (isSuccess (O.rerun params)) "F-RCP-UNREPLAYABLE" s!"re-running {text pl "judgment"} did not succeed"
  | _, h, .proof, j =>
    let pl := field j "payload"
    let st := sha (text pl "statement")
    do
      need (O.proven.contains st) "F-RCP-UNREPLAYABLE" "the statement was not re-checked by the kernel"
      need (signedByAuthority O (field pl "fidelity") (fidelityMessage h st target epoch)) "F-RCP-UNREPLAYABLE"
        "no pinned authority attests that the statement is the obligation"
  | 0, _, .citation, _ => .error ("F-RCP-UNREPLAYABLE", "the citation is nested beyond the fixed depth")
  | fuel + 1, _, .citation, j => do
    let pl := field j "payload"
    let card := field pl "card"
    match check Shapes.theoremCard card with
    | .error e => throw (e.code, e.detail)
    | .ok () => pure ()
    let cardSha := match Frame.jcsDigest "GAI-MUA/JCS/EVIDENCE-PACKAGE/v1" "gaimua.theorem-card/v1" card with
      | .ok d => d.hex
      | .error e => "unavailable:" ++ e.code
    need (signedByAuthority O (field pl "registry_signature") (cardMessage cardSha)) "F-RCP-UNREPLAYABLE"
      "the theorem card is not signed by a pinned registry authority"
    let hyps := Check.strList card "hypotheses"
    let subs := (pl.getArr? "hypothesis_receipts").getD []
    hyps.foldlM (fun _ hy => do
      match subs.find? (fun s => text s "obligation" == hy) with
      | none => throw ("F-RCP-UNREPLAYABLE", s!"the hypothesis {hy} of the cited theorem has no receipt")
      | some s =>
        let k ← binding reg subject hy target epoch s
        evidence O reg subject target epoch fuel hy k s) ()
  | _, h, .authority, j =>
    need (signedByAuthority O (field (field j "payload") "decision") (decisionMessage subject h target epoch))
      "F-RCP-UNREPLAYABLE" "the decision is not signed by a pinned authority"

def citationDepth : Nat := 4

/-- One receipt for the hypothesis `h` of the rule `subject`. -/
def receiptOk (O : Oracles) (reg : List Obligation) (subject target epoch h : String) (j : Json) : R Unit := do
  let k ← binding reg subject h target epoch j
  evidence O reg subject target epoch citationDepth h k j

/-- The first receipt among `rs` that discharges `h`, or the reason the last candidate failed. -/
def discharge (O : Oracles) (reg : List Obligation) (subject target epoch h : String) (rs : List Json) : R Unit :=
  rs.foldl (fun acc j => match acc with
    | .ok () => .ok ()
    | .error _ => if text j "obligation" == h then receiptOk O reg subject target epoch h j else acc)
    (.error ("F-RCP-FIELD-ABSENT", s!"no receipt discharges {h}"))

/-- The licence gate on receipts. -/
@[gaimua_req "GM-ART-037" "GM-ART-036" "GM-TOP-204"]
def grantReceipts (O : Oracles) (reg : List Obligation) (r : Rule) (target epoch : String) (rs : List Json) :
    Except (String × String) Unit :=
  if r.never then .error (r.code, s!"{r.id}: {r.statement}")
  else match r.requires.find? (fun h => (discharge O reg r.id target epoch h rs).isOk == false) with
    | some h =>
      let why := match discharge O reg r.id target epoch h rs with
        | .error (c, d) => s!"{c}: {d}"
        | .ok () => ""
      .error (r.code, s!"{r.id}: {r.statement} (undischarged: {h}; {why})")
    | none => .ok ()

theorem discharge_ok (O : Oracles) (reg : List Obligation) (s t e h : String) :
    ∀ (rs : List Json) (acc : R Unit), (acc = .ok () → False) →
      rs.foldl (fun acc j => match acc with
        | .ok () => .ok ()
        | .error _ => if text j "obligation" == h then receiptOk O reg s t e h j else acc) acc = .ok () →
      ∃ j ∈ rs, receiptOk O reg s t e h j = .ok ()
  | [], acc, hacc, hf => absurd hf hacc
  | j :: rs, acc, hacc, hf => by
    simp only [List.foldl_cons] at hf
    cases acc with
    | ok u => exact absurd rfl hacc
    | error x =>
      simp only at hf
      by_cases hj : (text j "obligation" == h) = true
      · simp only [hj, ↓reduceIte] at hf
        cases hr : receiptOk O reg s t e h j with
        | ok u => cases u; exact ⟨j, List.mem_cons_self, hr⟩
        | error y =>
          rw [hr] at hf
          obtain ⟨j', hj', h'⟩ := discharge_ok O reg s t e h rs (.error y) (by simp) hf
          exact ⟨j', List.mem_cons_of_mem _ hj', h'⟩
      · simp only [hj, Bool.false_eq_true, ↓reduceIte] at hf
        obtain ⟨j', hj', h'⟩ := discharge_ok O reg s t e h rs (.error x) (by simp) hf
        exact ⟨j', List.mem_cons_of_mem _ hj', h'⟩

/-- **Discharge by receipt.** A move is admitted only when it is not a prohibition and every hypothesis it needs has a
receipt among those supplied that passes its binding and its evidence check. -/
@[gaimua_req "GM-ART-037" "GM-ART-036" "GM-TOP-204"]
theorem grantReceipts_ok (O : Oracles) (reg : List Obligation) (r : Rule) (t e : String) (rs : List Json)
    (h : grantReceipts O reg r t e rs = .ok ()) :
    r.never = false ∧ ∀ x ∈ r.requires, ∃ j ∈ rs, receiptOk O reg r.id t e x j = .ok () := by
  unfold grantReceipts at h
  split at h
  · cases h
  · rename_i hn
    refine ⟨by simpa using hn, fun x hx => ?_⟩
    split at h
    · cases h
    · rename_i hf
      have := List.find?_eq_none.mp hf x hx
      have hd : discharge O reg r.id t e x rs = .ok () := by
        cases hd : discharge O reg r.id t e x rs with
        | ok u => cases u; rfl
        | error y => simp [hd, Except.isOk, Except.toBool] at this
      exact discharge_ok O reg r.id t e x rs _ (by simp) hd

/-- A prohibition is refused whatever receipts are supplied. -/
@[gaimua_req "GM-ART-037"]
theorem never_refused_receipts (O : Oracles) (reg : List Obligation) (r : Rule) (t e : String) (rs : List Json)
    (h : r.never = true) : (grantReceipts O reg r t e rs).isOk = false := by
  simp [grantReceipts, h, Except.isOk, Except.toBool]

/-- An authority receipt passes only on a signature that verifies under a pinned key. -/
@[gaimua_req "GM-ART-036" "GM-PRM-002"]
theorem authority_needs_signature (O : Oracles) (reg : List Obligation) (s t e h : String) (n : Nat) (j : Json)
    (hok : evidence O reg s t e n h .authority j = .ok ()) :
    ∃ key ∈ O.authorities, Ed25519.verify key (decisionMessage s h t e).toUTF8
      (hexBytes (text (field (field j "payload") "decision") "signature")) = true := by
  have hs : signedByAuthority O (field (field j "payload") "decision") (decisionMessage s h t e) = true := by
    cases n <;> simp only [evidence, need] at hok <;> split at hok <;> first | assumption | cases hok
  simp only [signedByAuthority, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨k, hk, hke⟩, hv⟩ := hs
  exact ⟨k, hk, by rw [hke]; exact hv⟩

end GaiMua.Licence
