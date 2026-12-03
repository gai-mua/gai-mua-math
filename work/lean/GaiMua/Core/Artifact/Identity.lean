module

public import GaiMua.Core.Artifact.Shapes
public import GaiMua.Core.Bytes.Frame
public import GaiMua.Core.Authority.Structure

/-!
# Identity: the envelope, the constitutional binding, and the lifecycles (Chapters 1, 20, 21, 25)

**Envelope.** The payload identity is the digest of the payload's RFC 8785 bytes under the domain
`GAI-MUA/JCS/ARTIFACT-PAYLOAD/v1`, with schema identifier `artifact_type@schema_version`; the record identity is the
digest of the envelope without `record_id` and without the mutable `lifecycle_state`, under
`GAI-MUA/JCS/ARTIFACT-RECORD/v1` (BACKFILL BF-007). The record identity therefore depends on the whole header, never
on the payload identity alone (`[GM-ART-020]`). `judgeEnvelope` recomputes both and refuses any mismatch;
`envelope_ok` states that an accepted envelope carries exactly the recomputed identities.

**Constitutional binding.** The digest is taken over the literal domain followed by the NCB-1 encoding of the
contract epoch and the seven ordered triples `(stable_id, canonical_role, root_value_ref)` with every field of each
value reference (§21.3; field numbering in BF-007). Validation resolves the signed-epoch registration, compares every
ordinal, stable identifier, role and value reference, and recomputes the digest; a stored digest alone is never
accepted (`[GM-ART-034]`). `binding_ok` states that an accepted binding's stored digest is the recomputed one.

**Lifecycles.** Each lifecycle is a finite transition table, and a transition it does not name is refused
(`[GM-KER-034]`).
-/

@[expose] public section

namespace GaiMua.Identity

open Check

abbrev J := Except Refusal

def refuse {α : Type} (code field detail : String) : J α := .error ⟨code, field, detail⟩

def lift {α : Type} (r : Except (String × String) α) : J α :=
  match r with
  | .ok a => .ok a
  | .error (c, d) => .error ⟨c, "", d⟩

def payloadDomain : String := "GAI-MUA/JCS/ARTIFACT-PAYLOAD/v1"
def recordDomain : String := "GAI-MUA/JCS/ARTIFACT-RECORD/v1"

def digestOr (r : Ncb1.R Frame.Digest) : String :=
  match r with
  | .ok d => d.hex
  | .error e => "unavailable:" ++ e.code

/-- The payload identity of an envelope. -/
@[gaimua_req "GM-ART-020"]
def payloadId (artifactType schemaVersion : String) (payload : Json) : String :=
  digestOr (Frame.jcsDigest payloadDomain (artifactType ++ "@" ++ schemaVersion) payload)

/-- The record identity: the envelope without `record_id` and `lifecycle_state`. -/
@[gaimua_req "GM-ART-020"]
def recordId (env : Json) : String :=
  match env with
  | .obj kvs => digestOr (Frame.jcsDigest recordDomain "gaimua.artifact-envelope/v1"
      (.obj (kvs.filter fun kv => kv.1 != "record_id" && kv.1 != "lifecycle_state")))
  | _ => ""

def checkEach (sh : Shape) : List Json → J Unit
  | [] => .ok ()
  | x :: xs => do check sh x; checkEach sh xs

/-- The structural judgment of an envelope (Chapter 20); `intake` additionally refuses a sealed or post-sealed
lifecycle state (`[GM-ART-028]`). -/
def envelopeStructure (env : Json) (intake : Bool) : J Unit := do
  let th := (env.get? "trace_header").getD .null
  -- the silent transformation disposition has its own identifier
  let silent := match th with
    | .obj _ => (th.get? "transformation_ref_disposition").isNone
    | _ => false
  if silent then
    refuse "F-ENV-DISPOSITION-SILENT" "trace_header.transformation_ref_disposition"
      "the transformation disposition is silent; give references or an explicit null"
  check Shapes.envelope env
  check Shapes.traceHeader th
  -- an antecedent that is not a content address is refused by the edge shape with F-ENV-EDGE-BY-NAME
  for e in (env.getArr? "provenance_edges").getD [] do
    check Shapes.provenanceEdge e
  if intake && env.getStr? "lifecycle_state" != some "DRAFTED" then
    refuse "F-ENV-INTAKE-SEALED" "lifecycle_state" "artifact intake neither validates nor seals"

/-- The identity judgment of an envelope. -/
def envelopeIdentity (env : Json) : J Unit :=
  if env.getStr? "payload_id" != some (payloadId ((env.getStr? "artifact_type").getD "")
      ((env.getStr? "schema_version").getD "") ((env.get? "payload").getD .null)) then
    refuse "F-ENV-PAYLOAD-ADDRESS-MISMATCH" "payload_id" "payload_id is not the content address of the payload"
  else if env.getStr? "record_id" != some (recordId env) then
    refuse "F-ENV-RECORD-ADDRESS-MISMATCH" "record_id" "record_id is not the address of the envelope header"
  else .ok ()

/-- The envelope judgment of Chapter 20. -/
@[gaimua_req "GM-ART-019" "GM-ART-020" "GM-ART-021" "GM-ART-022" "GM-ART-023" "GM-ART-027" "GM-ART-028" "GM-ART-072"
  "GM-KER-021" "GM-KER-029"]
def judgeEnvelope (env : Json) (intake : Bool) : J Unit := do
  envelopeStructure env intake
  envelopeIdentity env

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {v : β} (h : (x >>= f) = .ok v) :
    ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem envelopeIdentity_ok (env : Json) (h : envelopeIdentity env = .ok ()) :
    env.getStr? "payload_id" = some (payloadId ((env.getStr? "artifact_type").getD "")
      ((env.getStr? "schema_version").getD "") ((env.get? "payload").getD .null)) ∧
    env.getStr? "record_id" = some (recordId env) := by
  unfold envelopeIdentity at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h1 h2
      exact ⟨h1, h2⟩


/-- An accepted envelope carries exactly the recomputed payload and record identities (`[GM-ART-020]`). -/
@[gaimua_req "GM-ART-020"]
theorem envelope_ok (env : Json) (intake : Bool) (h : judgeEnvelope env intake = .ok ()) :
    env.getStr? "payload_id" = some (payloadId ((env.getStr? "artifact_type").getD "")
      ((env.getStr? "schema_version").getD "") ((env.get? "payload").getD .null)) ∧
    env.getStr? "record_id" = some (recordId env) := by
  unfold judgeEnvelope at h
  obtain ⟨u, _, h⟩ := bind_ok h
  exact envelopeIdentity_ok env h

/-! ## The constitutional binding -/

def ncbText (s : String) : Ncb1.Value := .text s "NFC"

def valueRefFields : List String :=
  ["artifact_ref", "canonical_hash", "schema_ref", "executable_or_service_identity_ref", "semantic_closure_ref",
   "dependency_lock_ref", "public_trust_material_ref", "root_epoch_id"]

/-- The NCB-1 value of a resolved root value reference: field `i` is the `i`-th of `valueRefFields`; an absent
optional field is absent from the record. -/
def valueRefValue (v : Json) : Ncb1.Value :=
  .record ((valueRefFields.zip (List.range valueRefFields.length)).filterMap fun (f, i) =>
    (v.getStr? f).map fun s => (i, ncbText s))

def entryValue (e : Json) : Ncb1.Value :=
  .record [(0, .int ((e.getInt? "ordinal").getD 0)), (1, ncbText ((e.getStr? "stable_id").getD "")),
    (2, ncbText ((e.getStr? "canonical_role").getD "")), (3, valueRefValue ((e.get? "root_value_ref").getD .null))]

/-- The NCB-1 value over which the binding digest is computed: the epoch and the seven ordered triples. -/
def bindingValue (epoch : String) (entries : List Json) : Ncb1.Value :=
  .record [(0, ncbText epoch), (1, .seq (entries.map entryValue))]

/-- The binding digest under a domain. -/
@[gaimua_req "GM-ART-032"]
def bindingDigest (domain epoch : String) (entries : List Json) : String :=
  match Ncb1.encode (bindingValue epoch entries) with
  | .ok bytes => digestOr (Frame.digest domain "gaimua.constitutional-binding/v1" ByteArray.empty Frame.ncb1 bytes)
  | .error e => "unavailable:" ++ e.code

def domainFor (cls : String) : String :=
  if cls == "evolution" then Frame.evolutionDomain else Frame.envelopeDomain

def isStableIdForm (s : String) : Bool := s.startsWith "V5-ROOT-"

def checkEntry (epoch : String) (i : Nat) (root : Structure.Root) (e : Json) : J Unit := do
  if e.getInt? "ordinal" != some (i + 1) then
    refuse "F-BIND-DUPLICATE" s!"entries[{i}].ordinal" "entries are duplicated or reordered"
  if e.getStr? "stable_id" != some root.stableId then
    refuse "F-BIND-SUBSTITUTED" s!"entries[{i}].stable_id" s!"slot {i + 1} must carry {root.stableId}"
  if e.getStr? "canonical_role" != some root.canonicalRole then
    refuse "F-BIND-ROLE-ALIAS" s!"entries[{i}].canonical_role" s!"slot {i + 1} has the canonical role '{root.canonicalRole}'"
  let v := (e.get? "root_value_ref").getD .null
  if (v.getStr? "artifact_ref").any isStableIdForm then
    refuse "F-BIND-ID-AS-VALUE" s!"entries[{i}].root_value_ref.artifact_ref" "a stable identifier is not a root value"
  check Shapes.rootValueRef v
  if v.getStr? "root_epoch_id" != some epoch then
    refuse "F-BIND-SUBSTITUTED" s!"entries[{i}].root_value_ref.root_epoch_id"
      "every entry's root epoch must equal the contract epoch"

def checkEntries (epoch : String) : Nat → List Structure.Root → List Json → J Unit
  | _, [], [] => .ok ()
  | i, r :: rs, e :: es => do checkEntry epoch i r e; checkEntries epoch (i + 1) rs es
  | _, _, _ => .ok ()

def refsOf (entries : List Json) : List String :=
  entries.map fun e => (((e.get? "root_value_ref").getD .null).getStr? "artifact_ref").getD ""

/-- Everything up to the digest: form, domain, the seven entries, distinctness, the signed-epoch registration. The
registration is `{epoch, values: [seven value references]}`, or `null` when the epoch has none. -/
def bindingPrelim (b : Json) (cls : String) (registration : Json) : J (String × List Json) := do
  if (b.get? "root_set").isSome || (b.getStr? "digest_domain").any (Frame.legacyDomains.contains ·) then
    refuse "F-BIND-LEGACY-FORM" "root_set" "the legacy root-set form is refused"
  check Shapes.constitutionalBinding b
  let epoch := (b.getStr? "contract_epoch").getD ""
  if b.getStr? "digest_domain" != some (domainFor cls) then
    refuse "F-BIND-DOMAIN-WRONG" "digest_domain" s!"a {cls}-class binding is computed under {domainFor cls}"
  let entries := (b.getArr? "ordered_stable_root_role_value_refs").getD []
  if entries.length < 7 then refuse "F-BIND-OMITTED" "ordered_stable_root_role_value_refs" "fewer than seven entries"
  if entries.length > 7 then refuse "F-BIND-DUPLICATE" "ordered_stable_root_role_value_refs" "more than seven entries"
  checkEntries epoch 0 Structure.roots entries
  if !(refsOf entries).Nodup then
    refuse "F-BIND-DUPLICATE" "root_value_ref" "the seven root value references must be pairwise distinct"
  match registration with
  | .null => refuse "F-BIND-EPOCH-UNREGISTERED" "contract_epoch" s!"the epoch {epoch} has no signed registration"
  | reg =>
    if reg.getStr? "epoch" != some epoch then
      refuse "F-BIND-EPOCH-UNREGISTERED" "contract_epoch" s!"the epoch {epoch} has no signed registration"
    let vals := (reg.getArr? "values").getD []
    let given := entries.map fun e => Json.canonical ((e.get? "root_value_ref").getD .null)
    if vals.map Json.canonical != given then
      refuse "F-BIND-SUBSTITUTED" "root_value_ref"
        "a value reference differs from the signed-epoch registration (joint substitution)"
  return (epoch, entries)

def bindingDigestCheck (b : Json) (cls : String) (ee : String × List Json) : J Unit :=
  if b.getStr? "constitutional_binding_digest" == some (bindingDigest (domainFor cls) ee.1 ee.2) then .ok ()
  else refuse "F-BIND-SUBSTITUTED" "constitutional_binding_digest" "the recomputed digest differs from the stored one"

/-- Binding validation (§21.5). -/
@[gaimua_req "GM-ART-002" "GM-ART-029" "GM-ART-030" "GM-ART-031" "GM-ART-032" "GM-ART-033" "GM-ART-034" "GM-ART-073"]
def validateBinding (b : Json) (cls : String) (registration : Json) : J Unit := do
  let ee ← bindingPrelim b cls registration
  bindingDigestCheck b cls ee

/-- An accepted binding's stored digest is the digest recomputed from its epoch and seven entries under the domain
of its class: no binding is accepted on a stored digest alone (`[GM-ART-034]`). -/
@[gaimua_req "GM-ART-032" "GM-ART-034"]
theorem binding_ok (b : Json) (cls : String) (reg : Json) (h : validateBinding b cls reg = .ok ()) :
    ∃ epoch entries, bindingPrelim b cls reg = .ok (epoch, entries) ∧
      b.getStr? "constitutional_binding_digest" = some (bindingDigest (domainFor cls) epoch entries) := by
  unfold validateBinding at h
  obtain ⟨⟨epoch, entries⟩, hp, h⟩ := bind_ok h
  refine ⟨epoch, entries, hp, ?_⟩
  unfold bindingDigestCheck at h
  split at h
  · rename_i he; simpa using he
  · cases h

/-! ## Lifecycles (§1.10, §20.4, §25.4) -/

structure Machine where
  name : String
  transitions : List (String × String)
  terminals : List String

def artifactMachine : Machine := ⟨"artifact", [("DRAFTED", "VALIDATED"), ("DRAFTED", "RETRACTED"),
  ("VALIDATED", "SEALED"), ("VALIDATED", "RETRACTED"), ("SEALED", "SUPERSEDED"), ("SEALED", "RETRACTED")],
  ["SUPERSEDED", "RETRACTED"]⟩
def eventMachine : Machine := ⟨"event", [("RECEIVED", "VALIDATED"), ("VALIDATED", "DEDUPED"), ("DEDUPED", "APPLIED"),
  ("APPLIED", "ACKED"), ("APPLIED", "FAILED")], ["ACKED", "FAILED"]⟩
def citationMachine : Machine := ⟨"citation", [("RECORDED", "LOCATOR_VERIFIED"),
  ("LOCATOR_VERIFIED", "SNAPSHOT_VERIFIED"), ("SNAPSHOT_VERIFIED", "ACCEPTED"), ("SNAPSHOT_VERIFIED", "DISPUTED")],
  ["ACCEPTED", "DISPUTED"]⟩
def replayMachine : Machine := ⟨"replay", [("QUEUED", "ENVIRONMENT_PINNED"), ("ENVIRONMENT_PINNED", "RUNNING"),
  ("RUNNING", "COMPARED"), ("COMPARED", "MATCH"), ("COMPARED", "DIVERGED")], ["MATCH", "DIVERGED"]⟩
def receiptChain : List String :=
  ["SOURCE_BOUND", "TARGET_BOUND", "FIDELITY_CHECKED", "PROOF_CANDIDATE", "KERNEL_REPLAYED", "RECEIPT_ISSUED"]
def receiptMachine : Machine := ⟨"receipt", receiptChain.zip receiptChain.tail, ["RECEIPT_ISSUED"]⟩

def machines : List Machine := [artifactMachine, eventMachine, citationMachine, replayMachine, receiptMachine]

/-- A transition is admitted exactly when the lifecycle names it. -/
@[gaimua_req "GM-KER-034" "GM-ART-024"]
def transition (m : Machine) (src dst : String) : J Unit :=
  if m.transitions.contains (src, dst) then .ok ()
  else refuse "F-ENV-SEALED-MUTATED" "lifecycle_state" s!"the {m.name} lifecycle names no transition {src} → {dst}"

/-- No terminal state of any lifecycle has a successor. -/
@[gaimua_req "GM-KER-034"]
theorem terminals_final : ∀ m ∈ machines, ∀ t ∈ m.terminals, ∀ tr ∈ m.transitions, tr.1 ≠ t := by decide

/-- A sealed artifact moves only to a terminal state: it is never changed in place (`[GM-ART-024]`). -/
@[gaimua_req "GM-ART-024" "GM-ART-025"]
theorem sealed_only_terminal : ∀ tr ∈ artifactMachine.transitions, tr.1 = "SEALED" → tr.2 ∈ artifactMachine.terminals := by
  decide

/-- A replay may diverge: `DIVERGED` is a named terminal (`[GM-KER-037]`). -/
@[gaimua_req "GM-KER-037"]
theorem replay_may_diverge : ("COMPARED", "DIVERGED") ∈ replayMachine.transitions := by decide

/-- The admissible receipt histories: the prefixes of the receipt lifecycle. -/
def receiptPrefixes : List (List String) := (List.range (receiptChain.length + 1)).map (receiptChain.take ·)

/-- A recorded receipt history must be a prefix of the receipt lifecycle (`[GM-ART-053]`). -/
@[gaimua_req "GM-ART-053"]
def receiptHistory (xs : List String) : J Unit :=
  if receiptPrefixes.contains xs then .ok ()
  else refuse "F-RCP-FIELD-ABSENT" "lifecycle" "the receipt lifecycle states were not entered in order"

/-- An issued receipt passed through every state, the fidelity check before the proof candidate. -/
@[gaimua_req "GM-ART-053" "GM-KER-023"]
theorem receipt_needs_fidelity (xs : List String) (h : receiptHistory xs = .ok ())
    (hl : xs.getLast? = some "RECEIPT_ISSUED") : xs = receiptChain := by
  unfold receiptHistory at h
  split at h
  · rename_i hp
    have hmem : xs ∈ receiptPrefixes := by simpa using hp
    have key : ∀ ys ∈ receiptPrefixes, ys.getLast? = some "RECEIPT_ISSUED" → ys = receiptChain := by decide
    exact key xs hmem hl
  · cases h

end GaiMua.Identity
