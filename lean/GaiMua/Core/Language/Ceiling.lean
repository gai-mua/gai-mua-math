module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Authority.Ed25519
public import GaiMua.Core.Bytes.Frame

/-!
# Chapter 47: the GMLS constitution — ceiling, thin waist, forge, identity

* **The ceiling** (`[GM-GML-002]`, `[GM-GML-003]`, `[GM-GML-017]`, `[GM-GML-018]`, `[GM-GML-019]`). The subsystem
  proposes, analyses, validates within bounds and assembles evidence; the five prohibited acts are refused and the
  artifact quarantined (`act_sound`). The eight authorities are held by eight distinct principals, none of them a
  candidate producer (`bindings_sound`); agreement among proposers composes no authority; popularity, consensus,
  replay and plausibility are never a status; a signature authenticates bytes; a candidate never acts on itself.
* **The thin waist** (`[GM-GML-004]`–`[GM-GML-007]`). A stateful call carries the fourteen fields of
  `V3-ARC-CTR-306` (the field list of the source contract), signed by a pinned key over the canonical digest of the
  other thirteen (`checkContext_sound`); ambient state supplies nothing. The allowance of `V3-ARC-CTR-347` is
  charged once per request digest, whatever the retries, branches, duplicate deliveries or interleavings
  (`run_monotone`, `run_charged_once`). The work order is the only entrance; the run manifest pins every epoch, and
  a missing or latest epoch is a bounded failure.
* **The forge and the constitution** (`[GM-GML-008]`–`[GM-GML-010]`). Stages compose only along registered
  interfaces; the package constitution references only earlier kinds in its fixed order, so it is acyclic
  (`constitution_acyclic`); a quarantine is cleared only by an independent principal, into a successor.
* **Identity and the chain** (`[GM-GML-011]`–`[GM-GML-016]`, `[GM-GML-020]`, `[GM-GML-021]`). A language is the digest
  of its complete typed package, names and version labels excluded; a change needs a successor payload; the seven
  kinds are not interchangeable; each link of the chain has its own evidence; a round trip is a syntax invariant; a
  candidate axiom inherits no status and obligations are monotone; a run ends in a typed outcome and claims no
  logical completeness; a receipt is read at its predicate and scope.
-/

@[expose] public section

namespace GaiMua.Language.Ceiling

open Check Identity Universe

/-! ## §47.1 The ceiling and the authorities -/

def permittedActs : List String := ["propose", "analyse", "validate-bounded", "assemble-evidence", "request-status"]

@[gaimua_req "GM-GML-002"]
def act (a : String) : J Unit :=
  req (permittedActs.contains a) "F-GML-CEILING-EXCEEDED" "act"
    s!"GMLS may propose a language artifact; it may not {a} (the artifact is quarantined)"

@[gaimua_req "GM-GML-002"]
theorem act_sound (a : String) (h : act a = .ok ()) : a ∈ permittedActs := List.contains_iff_mem.mp (req_ok h)

/-- The eight authorities of §47.1. -/
def authorities : List String :=
  ["syntax", "formation", "semantic-review", "proof-kernel", "receipt-issuer", "status", "activation", "publication"]

/-- The candidate-producing components; none of them holds an authority. -/
def producers : List String := ["GMLS", "forge", "GCA", "GDRA", "manifestation"]

@[gaimua_req "GM-GML-003"]
def checkBindings (b : List (String × String)) : J Unit := do
  req (authorities.all fun a => (b.filter (·.1 == a)).length == 1) "F-GML-COMPOSED-AUTHORITY" "authority_bindings"
    "each of the eight authorities is bound once"
  req (distinct (b.map (·.2))) "F-GML-COMPOSED-AUTHORITY" "authority_bindings"
    "the eight authorities are held by separate principals"
  req (b.all fun (_, p) => !p.isEmpty && !producers.contains p) "F-GML-COMPOSED-AUTHORITY" "authority_bindings"
    "no candidate-producing component holds an authority"

@[gaimua_req "GM-GML-003"]
theorem bindings_sound (b : List (String × String)) (h : checkBindings b = .ok ()) :
    (∀ a ∈ authorities, (b.filter (·.1 == a)).length = 1) ∧ (b.map (·.2)).Nodup ∧ ∀ x ∈ b, x.2 ∉ producers := by
  unfold checkBindings at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  have h3 := req_ok h
  refine ⟨fun a ha => by simpa using List.all_eq_true.mp h1 a ha, distinct_nodup _ h2, fun x hx hp => ?_⟩
  have := List.all_eq_true.mp h3 x hx
  simp_all

/-- Agreement among candidate producers is agreement among proposers. -/
@[gaimua_req "GM-GML-003"]
def fromAgreement (components : Nat) : J Unit :=
  refuse "F-GML-COMPOSED-AUTHORITY" "authority" s!"agreement among {components} proposers composes no authority"

/-- What the subsystem emits: evidence or a status request, never a status decision; and no basis of laundering. -/
@[gaimua_req "GM-GML-017"]
def emit (kind basis : String) : J Unit := do
  req (kind == "evidence" || kind == "status-request") "F-GML-STATUS-LAUNDERED" "kind"
    "the language subsystem emits evidence or a status request, never a status decision"
  req (!["popularity", "validator-consensus", "replay-success", "plausibility"].contains basis || kind == "evidence")
    "F-GML-STATUS-LAUNDERED" "basis" s!"{basis} is recorded as evidence and routed to no status"

@[gaimua_req "GM-GML-018"]
def readSignature (asWhat : String) : J Unit :=
  req (asWhat == "authenticates-bytes") "F-GML-SIGNATURE-AS-TRUTH" "signature"
    "a signature authenticates exact approved bytes; it does not create mathematical truth"

/-- An act on a candidate: only the authority it belongs to may perform it, and never the candidate. -/
@[gaimua_req "GM-GML-019"]
def actOnCandidate (actor candidate act_ : String) : J Unit := do
  req (actor != candidate) "F-GML-SELF-PROMOTION" "actor"
    s!"a candidate does not {act_} itself"
  req (match act_ with
    | "promote" | "change-protected-status" | "activate" => actor == "promotion-authority"
    | "rollback" => actor == "rollback-controller"
    | "publish" => actor == "publication-authority"
    | "sign" => actor == "signing-root"
    | "admit" | "count" => actor == "admission-authority"
    | _ => false) "F-GML-SELF-PROMOTION" "authority" s!"only its authority may {act_}"

/-! ## §47.2 The thin waist -/

/-- The fields of `V3-ARC-CTR-306 AuthenticatedInvocationContext` (the frozen contract's required list). -/
def contextFields : List String :=
  ["payload_id", "record_id", "trace_header", "principal_identity", "operation", "request_digest", "boundary_id",
   "capability_epoch", "registry_epoch", "policy_epoch", "nonce", "expires_at", "signature", "replay_position"]

theorem fourteen : contextFields.length = 14 := rfl

/-- The fields the signature binds: all but the signature itself. -/
def signedFields : List String := contextFields.filter (· != "signature")

def projectFields (ctx : Json) : Json := .obj (signedFields.map fun k => (k, (ctx.get? k).getD .null))

/-- The message a context signature covers: the payload identity (Part III) of the thirteen signed fields. -/
def contextMessage (ctx : Json) : String :=
  let d := payloadId "invocation-context-signed" "1" (projectFields ctx)
  if d.length == 64 then "GAI-MUA/INVOCATION-CONTEXT/v1|" ++ d else ""

def hexOf (j : Json) (k : String) : ByteArray := ((j.getStr? k).bind Hex.decode).getD ByteArray.empty

/-- A context is accepted when every one of the fourteen fields is present, its principal is a pinned key, the
signature verifies over the thirteen signed fields, it has not expired at `now`, and its nonce is fresh. -/
@[gaimua_req "GM-GML-004"]
def checkContext (pinned : List String) (now : Nat) (seenNonces : List String) (ctx : Json) : J Unit := do
  req (contextFields.all fun k => (ctx.get? k).isSome) "F-GML-AMBIENT-AUTHORITY" "invocation_context"
    "a stateful call carries every one of the fourteen fields of its invocation context"
  let pk := (ctx.getStr? "principal_identity").getD ""
  req (pinned.contains pk) "F-GML-AMBIENT-AUTHORITY" "principal_identity" "the principal is not a pinned key"
  let msg := contextMessage ctx
  req (!msg.isEmpty && Ed25519.verify (hexOf ctx "principal_identity") msg.toUTF8 (hexOf ctx "signature"))
    "F-GML-AMBIENT-AUTHORITY" "signature" "the signature does not bind the context; caller authority is never ambient"
  req (((ctx.getInt? "expires_at").getD 0).toNat > now) "F-GML-AMBIENT-AUTHORITY" "expires_at" "the context has expired"
  req (!seenNonces.contains ((ctx.getStr? "nonce").getD "")) "F-GML-AMBIENT-AUTHORITY" "nonce" "the nonce is reused"

/-- An accepted context carries all fourteen fields, and its signature, by a pinned principal, verifies over the
canonical digest of the thirteen signed fields — so a change to any of them requires a new signature: a new request. -/
@[gaimua_req "GM-GML-004"]
theorem checkContext_sound (pinned : List String) (now : Nat) (seen : List String) (ctx : Json)
    (h : checkContext pinned now seen ctx = .ok ()) :
    (∀ k ∈ contextFields, (ctx.get? k).isSome) ∧ pinned.contains ((ctx.getStr? "principal_identity").getD "") ∧
      Ed25519.verify (hexOf ctx "principal_identity") (contextMessage ctx).toUTF8 (hexOf ctx "signature") = true := by
  unfold checkContext at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  obtain ⟨h3, _⟩ := req_bind_ok h
  simp only [Bool.and_eq_true] at h3
  exact ⟨fun k hk => List.all_eq_true.mp h1 k hk, h2, h3.2⟩

/-- The capability allowance: what remains, and the request digests already charged. -/
structure Allowance where
  remaining : Nat
  charged : List String
  deriving DecidableEq, Repr

/-- Charge a request: a digest already charged is a retry, a branch of the same request or a duplicate delivery,
and changes nothing; a new digest is charged once, atomically, before any effect. -/
@[gaimua_req "GM-GML-005"]
def consume (a : Allowance) (digest : String) (cost : Nat) : J Allowance :=
  if a.charged.contains digest then .ok a
  else if cost ≤ a.remaining then .ok ⟨a.remaining - cost, digest :: a.charged⟩
  else refuse "F-GML-ALLOWANCE-REFILLED" "allowance" "the allowance is exhausted; it is never refilled"

/-- A sequence of deliveries, in any order and with any repetitions (concurrent dispatch is some interleaving). -/
def run (a : Allowance) : List (String × Nat) → J Allowance
  | [] => .ok a
  | (d, c) :: rest => do run (← consume a d c) rest

theorem consume_inv (a b : Allowance) (d : String) (c : Nat) (h : consume a d c = .ok b) :
    b.remaining ≤ a.remaining ∧ (a.charged.Nodup → b.charged.Nodup) ∧ (∀ x ∈ a.charged, x ∈ b.charged) := by
  unfold consume at h
  split at h
  · cases h; exact ⟨Nat.le_refl _, id, fun _ hx => hx⟩
  · split at h
    · rename_i hn _
      cases h
      refine ⟨Nat.sub_le _ _, fun hd => List.nodup_cons.mpr ⟨by simpa using hn, hd⟩, fun x hx => List.mem_cons_of_mem _ hx⟩
    · simp [refuse] at h

/-- The allowance never grows. -/
@[gaimua_req "GM-GML-005"]
theorem run_monotone : ∀ (es : List (String × Nat)) (a b : Allowance), run a es = .ok b → b.remaining ≤ a.remaining
  | [], a, b, h => by cases h; exact Nat.le_refl _
  | (d, c) :: rest, a, b, h => by
    unfold run at h
    cases hc : consume a d c with
    | error e => rw [hc] at h; cases h
    | ok a' =>
      rw [hc] at h
      exact Nat.le_trans (run_monotone rest a' b h) (consume_inv a a' d c hc).1

/-- Each request digest is charged at most once. -/
@[gaimua_req "GM-GML-005"]
theorem run_charged_once : ∀ (es : List (String × Nat)) (a b : Allowance), a.charged.Nodup → run a es = .ok b →
    b.charged.Nodup
  | [], a, b, hn, h => by cases h; exact hn
  | (d, c) :: rest, a, b, hn, h => by
    unfold run at h
    cases hc : consume a d c with
    | error e => rw [hc] at h; cases h
    | ok a' =>
      rw [hc] at h
      exact run_charged_once rest a' b ((consume_inv a a' d c hc).2.1 hn) h

/-- A repeated delivery of a charged request changes nothing. -/
@[gaimua_req "GM-GML-005"]
theorem duplicate_free (a : Allowance) (d : String) (c : Nat) (h : a.charged.contains d = true) : consume a d c = .ok a := by
  unfold consume
  simp only [h, ite_true]

/-- The only entrance: a work order; a research contribution only through a routed handoff record. -/
@[gaimua_req "GM-GML-006"]
def entrance (kind handoffRef : String) : J Unit :=
  req (kind == "work-order" || (kind == "routed-handoff" && !handoffRef.isEmpty)) "F-GML-DIRECT-CONTRIBUTION" "input"
    s!"a {kind} is not a language input; the work order is the sole entrance and research arrives routed"

/-- The epochs of `GMLSRunManifest` (§47.8). -/
def epochs : List String :=
  ["grammar_epoch", "lexicon_epoch", "semantics_epoch", "policy_epoch", "verifier_epoch", "toolchain_epoch",
   "world_epoch", "language_epoch", "registry_epoch", "capability_epoch", "source_epoch", "parser_epoch", "ocr_epoch",
   "tokenizer_epoch", "normalization_epoch", "canonicalization_epoch", "semantic_anchor_epoch", "proof_kernel_epoch",
   "model_checker_epoch", "dependency_lock_epoch"]

def pinnedValue (v : String) : Bool := !v.isEmpty && v != "latest" && !v.startsWith "latest" && v != "*"

/-- Every epoch is pinned; a missing or latest epoch is a bounded failure, and nothing is taken from ambient state
(the judgment reads the manifest and nothing else). -/
@[gaimua_req "GM-GML-007"]
def checkManifest (m : List (String × String)) : J Unit :=
  match epochs.find? fun e => !((m.lookup e).any pinnedValue) with
  | some e => refuse "F-GML-EPOCH-UNPINNED" e s!"{e} is missing or names a latest version: bounded failure"
  | none => .ok ()

/-- An accepted invocation manifest pins every epoch to an exact value. -/
@[gaimua_req "GM-GML-007"]
theorem checkManifest_sound (m : List (String × String)) (h : checkManifest m = .ok ()) :
    ∀ e ∈ epochs, ∃ v, m.lookup e = some v ∧ pinnedValue v = true := by
  unfold checkManifest at h
  split at h
  · simp [refuse] at h
  · rename_i hn
    intro e he
    have := List.find?_eq_none.mp hn e he
    simp only [Bool.not_eq_true', Bool.not_eq_false] at this
    cases hv : m.lookup e with
    | none => simp [hv] at this
    | some v => exact ⟨v, rfl, by simpa [hv] using this⟩

/-! ## §47.3 The forge and the constitution -/

/-- The ten stages, each with its registered input and output type. -/
def stages : List (String × String × String) :=
  [("collect", "work-order", "source-closure"), ("mine", "source-closure", "motif"), ("name", "motif", "lexicon"),
   ("notate", "lexicon", "notation"), ("ground", "notation", "anchor"), ("reconstruct", "anchor", "theory"),
   ("axiomatise", "theory", "axiom-analysis"), ("grow", "axiom-analysis", "candidate-package"),
   ("re-encode", "candidate-package", "re-encoding"), ("validate", "re-encoding", "validation-report")]

/-- An invocation: the stage, its interface identifier (in `V3-ARC-IF-197` … `V3-ARC-IF-237`), input and output type. -/
@[gaimua_req "GM-GML-008"]
def invoke (stage : String) (iface : Nat) (input output : String) : J Unit :=
  req (197 ≤ iface && iface ≤ 237 && stages.contains (stage, input, output)) "F-GML-STAGE-UNREGISTERED" "interface"
    s!"{stage} is invoked through its registered interface, from {input} to its declared output"

/-- Two stages compose only when the first's output is the second's input. -/
@[gaimua_req "GM-GML-008"]
def compose (a b : String) : J Unit :=
  match stages.find? (·.1 == a), stages.find? (·.1 == b) with
  | some (_, _, o), some (_, i, _) => req (o == i) "F-GML-STAGE-UNREGISTERED" "composition"
      s!"{a} does not compose with {b}: no registered path"
  | _, _ => refuse "F-GML-STAGE-UNREGISTERED" "composition" "the stage is not registered"

/-- The kinds of the package constitution in their fixed order (§47.3). -/
def constitution : List String :=
  ["language-core", "semantic-anchor", "theory-package", "release-manifest", "language-package", "judgment",
   "activation-record"]

def rankOf (k : String) : Nat := constitution.idxOf k

/-- A reference from an artifact of kind `a` to one of kind `b` points to an earlier kind. -/
@[gaimua_req "GM-GML-009"]
def checkReferences (refs : List (String × String)) : J Unit :=
  match refs.find? fun (a, b) => !(constitution.contains a && constitution.contains b && rankOf b < rankOf a) with
  | some (a, b) => refuse "F-GML-CYCLE-CREATED" "reference"
      s!"{a} → {b} reverses the constitution order: with {b} → {a} it would close a cycle"
  | none => .ok ()

/-- A path of accepted references. -/
inductive RefPath (refs : List (String × String)) : String → String → Prop where
  | edge {a b : String} : (a, b) ∈ refs → RefPath refs a b
  | trans {a b c : String} : RefPath refs a b → RefPath refs b c → RefPath refs a c

/-- The accepted constitution is acyclic: rank strictly decreases along every reference. -/
@[gaimua_req "GM-GML-009"]
theorem constitution_acyclic (refs : List (String × String)) (h : checkReferences refs = .ok ()) (a : String) :
    ¬ RefPath refs a a := by
  unfold checkReferences at h
  split at h
  · simp [refuse] at h
  · rename_i hn
    have hr : ∀ x y, (x, y) ∈ refs → rankOf y < rankOf x := by
      intro x y hxy
      have := List.find?_eq_none.mp hn (x, y) hxy
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
    have key : ∀ x y, RefPath refs x y → rankOf y < rankOf x := by
      intro x y p
      induction p with
      | edge hxy => exact hr _ _ hxy
      | trans _ _ ih1 ih2 => omega
    exact fun p => by have := key a a p; omega

/-- A quarantine is cleared by a principal independent of the producer, into a successor, never in place. -/
@[gaimua_req "GM-GML-010"]
def clearQuarantine (producer clearer : String) (inPlace : Bool) : J Unit :=
  req (clearer != producer && independent clearer && !producers.contains clearer && !inPlace) "F-GML-PRODUCER-CLEARS"
    "clearer" "an independent clearance is required, recorded as a successor"

/-! ## §47.4 Identity, kinds, the chain -/

/-- The payload identity of a language (the Part III fabric, `[GM-ART-020]`): the digest of its complete typed
package, name and version excluded. -/
def packageId (pkg : Json) : String :=
  let content := match pkg with
    | .obj kvs => Json.obj (kvs.filter fun (k, _) => k != "language_name" && k != "language_version")
    | j => j
  let d := payloadId "language-package" "1" content
  if d.length == 64 then d else ""

/-- Two records name the same language exactly when their package digests agree; a name or version label is never
evidence of identity. -/
@[gaimua_req "GM-GML-011"]
def sameLanguage (basis : String) (a b : Json) : J Bool := do
  req (basis == "package-digest") "F-GML-NAME-AS-IDENTITY" "basis" s!"a {basis} is not identity evidence"
  .ok (packageId a == packageId b && !(packageId a).isEmpty)

/-- A recorded payload identity is the digest of the package it labels: a changed package needs a successor payload. -/
@[gaimua_req "GM-GML-012"]
def checkPayload (claimedId : String) (pkg : Json) : J Unit :=
  req (claimedId == packageId pkg && !claimedId.isEmpty) "F-GML-SEALED-OVERWRITTEN" "payload_id"
    "the package changed under its identity: a change to any element requires a successor payload"

/-- The seven proposal kinds, and the role each may play. -/
def kinds : List String :=
  ["SurfaceNotation", "ExchangeLanguage", "IntermediateRepresentation", "ExperimentalCalculus", "TheoryDescription",
   "ProofAdapter", "Diagnostic"]

def roleOf : String → String
  | "SurfaceNotation" => "surface-notation" | "ExchangeLanguage" => "exchange"
  | "IntermediateRepresentation" => "canonical-ir" | "ExperimentalCalculus" => "experiment"
  | "TheoryDescription" => "theory-description" | "ProofAdapter" => "proof-adapter" | "Diagnostic" => "diagnostic"
  | _ => ""

@[gaimua_req "GM-GML-013"]
def useInRole (kind role : String) : J Unit := do
  req (kinds.contains kind) "F-GML-KIND-SUBSTITUTED" "proposal_kind" s!"{kind} is not a proposal kind"
  req (roleOf kind == role) "F-GML-KIND-SUBSTITUTED" "role" s!"a {kind} does not serve as {role}"

/-- The links of the chain of non-implications (§47.5), in order. -/
def chain : List String :=
  ["parse", "grounding", "type-correctness", "target-fidelity", "semantic-equivalence", "effectivity", "recovery"]

/-- A link is reported established only on evidence for that link. -/
@[gaimua_req "GM-GML-014"]
def reportLink (link : String) (evidence : List (String × String)) : J Unit :=
  req (chain.contains link && evidence.any fun (l, r) => l == link && !r.isEmpty) "F-GML-LINK-SKIPPED" "link"
    s!"{link} has no evidence of its own; a discharged earlier link discharges nothing later"

@[gaimua_req "GM-GML-015"]
def readRoundTrip (asWhat : String) : J Unit :=
  req (asWhat == "syntax-invariant") "F-GML-ROUNDTRIP-AS-MEANING" "receipt"
    s!"a round-trip receipt is a syntax invariant, not {asWhat}"

/-- A candidate axiom keeps its candidate status; a successor package keeps every assumption, loss and obligation of
its predecessor, an obligation leaving only with its discharge receipt. -/
@[gaimua_req "GM-GML-016"]
def successorPackage (axiomStatus : String) (old new : List String) (discharged : List String) : J Unit := do
  req (axiomStatus == "candidate") "F-GML-AXIOM-INHERITS" "axiom_status"
    "a candidate axiom never inherits theorem or approval status"
  req (old.all fun x => new.contains x || discharged.contains x) "F-GML-OBLIGATION-DROPPED" "obligations"
    "assumptions, losses and obligations are carried monotonically"

@[gaimua_req "GM-GML-016"]
theorem successorPackage_sound (s : String) (o n d : List String) (h : successorPackage s o n d = .ok ()) :
    s = "candidate" ∧ ∀ x ∈ o, x ∈ n ∨ x ∈ d := by
  unfold successorPackage at h
  obtain ⟨h1, h2⟩ := req_bind_ok h
  have := req_ok h2
  refine ⟨by simpa using h1, fun x hx => ?_⟩
  have := List.all_eq_true.mp this x hx
  simpa using this

/-! ## §47.7 The master loop and receipts -/

def failures : List String :=
  ["GrammarAmbiguity", "TypeError", "GroundingUnresolved", "SemanticLossUndeclared", "ReconstructionMismatch",
   "PackageLineageGap"]
def obstructions : List String :=
  ["BinderCapture", "AmbiguousPrecedence", "UnresolvedSemanticAnchor", "TargetStatusDrift", "DependencyDiamond",
   "EffectivityUnresolved", "None"]
def completenessClaims : List String :=
  ["logical-completeness", "semantic-adequacy", "soundness", "consistency", "conservativity", "theorem-discovery"]

@[gaimua_req "GM-GML-020"]
def checkOutcome (kind failure obstruction : String) (claims : List String) : J Unit := do
  req (kind == "CandidateLanguageBundle" || (kind == "LanguageFailure" && failures.contains failure))
    "F-GML-COMPLETENESS-CLAIMED" "kind" "a run terminates with a candidate bundle or a declared failure"
  req (obstructions.contains obstruction) "F-GML-COMPLETENESS-CLAIMED" "obstruction" "the obstruction is declared"
  req (!claims.any completenessClaims.contains) "F-GML-COMPLETENESS-CLAIMED" "claims"
    "operational completeness is not logical completeness, adequacy, soundness, consistency, conservativity or discovery"

/-- A receipt is read at its own predicate and scope, issued across a boundary distinct from the producer's. -/
@[gaimua_req "GM-GML-021"]
def readReceipt (predicate scope issuer producer readPredicate readScope : String) : J Unit := do
  req (!predicate.isEmpty && !scope.isEmpty && issuer != producer && !issuer.isEmpty) "F-GML-RECEIPT-OVERREAD"
    "receipt" "a verification receipt names its predicate and scope and crosses an identity and state boundary"
  req (readPredicate == predicate && readScope == scope) "F-GML-RECEIPT-OVERREAD" "reading"
    "a receipt is not read beyond its predicate and scope"

end GaiMua.Language.Ceiling
