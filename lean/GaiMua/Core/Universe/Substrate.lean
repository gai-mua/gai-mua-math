module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Math.Motive

/-!
# Chapter 39: MUE, a structured, non-vectorial latent space

* **Payload** (`[GM-MUE-010]`, `[GM-MUE-011]`). A substrate value is one of the eight typed kinds; an embedding or a
  score is refused (`admitValue_sound`). Identity is never inferred from proximity, label agreement, retrieval
  frequency or confidence; only an exact theorem under pinned hypotheses is a basis (`identityBasis_sound`).
* **The ten conditions** (`[GM-MUE-032]`). A substrate declaration states each of the ten conditions of §39.1;
  global addition, scaling, centroids and norms are refused, the five relations are disjoint values, and coordinate
  proximity issues at most a candidate comparison (`proximity_sound`).
* **Finite proxies** (`[GM-MUE-012]`, `[GM-MUE-013]`). A proxy's key binds its world, vertices, arrows and policy,
  so proxies differing in any of them are distinct (`ProxyKey.ext_iff`), and a cache answers only under the full key
  (`lookup_sound`); a query under the object's identity alone is refused. A proxy is never designated the general
  object. The worked example of §39.10 is decided by the kernel (`example_distinct`, `example_cache`).
* **Signatures and queries** (`[GM-MUE-033]`, `[GM-MUE-034]`). A signature value is on the axis its quantity belongs
  to, with source and method; observations are never read as an equivalence; a query declares its aspect, and
  equal dimensions, weights, ranks or character values never yield an equivalence.
* **Transport** (`[GM-MUE-014]`). A transport declares the six elements of `SubstrateTransport`; `NotDeclared` is
  never read as invertible (`inverse_sound`).
* **Idempotents** (`[GM-MUE-015]`). A candidate `p = aΔ + bz` is certified only by a checker independent of its
  producer, on the algebra identity of the presented algebra (`Δ² = Δ, Δz = zΔ = z, z² = 0`, exactly on the matrices
  presented) and on the coefficient profile `a² = a, (2a − 1)b = 0`; the certified candidates are exactly `0` and `Δ`
  (`certify_canon022`, CANON-022).
* **Sealed failures and non-equivalence** (`[GM-MUE-016]`, `[GM-MUE-035]`). The seven sealed failures are distinct
  values and an interface translating them is refused; a comparison carries its non-collapse relations, and a
  difference becomes a non-equivalence only with an exact, scoped preservation implication.
-/

@[expose] public section

namespace GaiMua.Universe.Substrate

open Check Identity Universe

/-! ## §39.1 Payload, identity and the ten conditions -/

/-- The eight kinds of authoritative payload (§39.1). -/
def payloadKinds : List String :=
  ["object", "map", "realisation", "operation", "assumption", "bound", "identity", "obligation"]

@[gaimua_req "GM-MUE-010"]
def admitValue (kind : String) : J Unit :=
  req (payloadKinds.contains kind) "F-MUE-VECTOR-PAYLOAD" "kind"
    s!"a {kind} is not a substrate value; the substrate admits only {payloadKinds}"

/-- An admitted substrate value is one of the eight typed kinds. -/
@[gaimua_req "GM-MUE-010"]
theorem admitValue_sound (k : String) (h : admitValue k = .ok ()) : k ∈ payloadKinds := by
  unfold admitValue at h
  exact List.contains_iff_mem.mp (req_ok h)

/-- What an identity claim rests on. -/
inductive IdentityBasis where
  | exactTheorem (receipt : String)
  | embeddingProximity | labelAgreement | retrievalFrequency | modelConfidence
  deriving DecidableEq, Repr

@[gaimua_req "GM-MUE-011"]
def identityBasis : IdentityBasis → J Unit
  | .exactTheorem r => req (!r.isEmpty) "F-MUE-IDENTITY-FROM-PROXIMITY" "basis" "an exact theorem names its receipt"
  | .embeddingProximity => refuse "F-MUE-IDENTITY-FROM-PROXIMITY" "basis" "proximity in an embedding is not identity"
  | .labelAgreement => refuse "F-MUE-IDENTITY-FROM-PROXIMITY" "basis" "agreement of labels is not identity"
  | .retrievalFrequency => refuse "F-MUE-IDENTITY-FROM-PROXIMITY" "basis" "retrieval frequency is not identity"
  | .modelConfidence => refuse "F-MUE-IDENTITY-FROM-PROXIMITY" "basis" "model confidence is not identity"

/-- An identity is admitted only on an exact theorem with its receipt. -/
@[gaimua_req "GM-MUE-011"]
theorem identityBasis_sound (b : IdentityBasis) (h : identityBasis b = .ok ()) :
    ∃ r, b = .exactTheorem r ∧ r ≠ "" := by
  cases b with
  | exactTheorem r => exact ⟨r, rfl, by simpa using req_ok h⟩
  | _ => simp_all [identityBasis, refuse]

/-- The ten conditions of a non-vectorial latent space ([S01, Vol. III, §15.2, pp. 8244–8245]). -/
def tenConditions : List String :=
  ["world-typed-sorts", "partial-world-indexed-operations", "disjoint-relations", "higher-identity", "typed-transport",
   "local-records-without-amalgamation", "structural-uncertainty", "no-global-linear-structure",
   "vectors-lossy-auxiliary", "proximity-at-most-candidate-comparison"]

/-- A substrate declaration states every one of the ten conditions. -/
@[gaimua_req "GM-MUE-032"]
def checkDeclaration (declared : List String) : J Unit :=
  req (tenConditions.all declared.contains) "F-MUE-FLATTENED" "conditions"
    s!"the substrate does not meet {tenConditions.filter (!declared.contains ·)}"

/-- The global linear operations no substrate assumes. -/
def globalLinear : List String := ["add", "scale", "centroid", "norm", "average"]

@[gaimua_req "GM-MUE-032"]
def operation (op : String) : J Unit :=
  req (!globalLinear.contains op) "F-MUE-FLATTENED" "operation" s!"{op} assumes a global vector structure"

/-- The five relations of the substrate, kept disjoint (§39.1). -/
inductive Relation where
  | equality | isomorphism | equivalence | homotopy | comparison
  deriving DecidableEq, Repr

def Relation.tag : Relation → String
  | .equality => "equality" | .isomorphism => "isomorphism" | .equivalence => "equivalence"
  | .homotopy => "homotopy" | .comparison => "candidate-comparison"

@[gaimua_req "GM-MUE-032"]
theorem Relation.tag_injective (a b : Relation) (h : a.tag = b.tag) : a = b := by
  cases a <;> cases b <;> simp_all [Relation.tag]

/-- Coordinate proximity may issue a candidate comparison and nothing stronger. -/
@[gaimua_req "GM-MUE-032"]
def fromProximity (r : Relation) : J Unit :=
  req (r == .comparison) "F-MUE-FLATTENED" "relation" s!"coordinate proximity cannot issue {r.tag}"

@[gaimua_req "GM-MUE-032"]
theorem proximity_sound (r : Relation) (h : fromProximity r = .ok ()) : r = .comparison := by
  simpa using req_ok h

/-! ## §39.2 Finite proxies -/

/-- The identity of a finite proxy: its ambient world, selected vertices and arrows, and selection policy. -/
structure ProxyKey where
  world : String
  vertices : List String
  arrows : List String
  policy : String
  deriving DecidableEq, Repr

/-- `FiniteProxyArtifact` (§39.8), as received. -/
structure Proxy where
  key : ProxyKey
  target : String
  designation : String
  generalClaim : String
  deriving DecidableEq, Repr

@[gaimua_req "GM-MUE-012" "GM-MUE-013"]
def checkProxy (p : Proxy) : J Unit := do
  req (!p.key.world.isEmpty && !p.key.policy.isEmpty && !p.key.vertices.isEmpty && !p.target.isEmpty)
    "F-MUE-PROXY-IDENTITY-INCOMPLETE" "proxy_id" "a proxy's identity binds its world, selection and policy"
  req (p.designation == "Proxy" && p.generalClaim == "None") "F-MUE-PROXY-AS-GENERAL" "proxy_designation"
    "a finite proxy is designated Proxy and makes no claim about the approximated object"

/-- Two proxies are the same artifact exactly when world, vertices, arrows and policy all agree. -/
@[gaimua_req "GM-MUE-012"]
theorem proxy_distinct (a b : ProxyKey) (h : a.world ≠ b.world ∨ a.vertices ≠ b.vertices ∨ a.arrows ≠ b.arrows ∨
    a.policy ≠ b.policy) : a ≠ b := by
  intro e; subst e; simp at h

/-- A cache of results about proxies, keyed by the proxy's full identity. -/
abbrev Cache (α : Type) := List (ProxyKey × α)

/-- A query names a full proxy key or only an object's identity; only the first resolves. -/
inductive Query where
  | proxy (k : ProxyKey)
  | object (world objectId : String)
  deriving DecidableEq, Repr

@[gaimua_req "GM-MUE-012"]
def lookup {α : Type} (c : Cache α) : Query → J α
  | .proxy k => match c.lookup k with
    | some r => .ok r
    | none => refuse "F-MUE-PROXY-IDENTITY-INCOMPLETE" "proxy_id" "no result is recorded under this proxy"
  | .object _ o => refuse "F-MUE-PROXY-IDENTITY-INCOMPLETE" "proxy_id"
      s!"{o} is an object, not a proxy; a result about a proxy is cached under the proxy's identity"

/-- A resolved query names a proxy key under which the result was recorded. -/
@[gaimua_req "GM-MUE-012"]
theorem lookup_sound {α : Type} (c : Cache α) (q : Query) (r : α) (h : lookup c q = .ok r) :
    ∃ k, q = .proxy k ∧ c.lookup k = some r := by
  cases q with
  | proxy k =>
    refine ⟨k, rfl, ?_⟩
    simp only [lookup] at h
    cases hl : c.lookup k with
    | none => rw [hl] at h; simp [refuse] at h
    | some x => rw [hl] at h; cases h; rfl
  | object w o => simp [lookup, refuse] at h

/-- The names a proxy is never given (§39.2). -/
def generalNames : List String := ["general motive", "motive", "the motive", "Motive"]

/-- Naming or promoting a proxy as the general object is refused; the failure carries authority effect none. -/
@[gaimua_req "GM-MUE-013"]
def nameProxy (name : String) : J Unit :=
  req (!generalNames.contains name) "F-MUE-PROXY-AS-GENERAL" "name"
    s!"a finite proxy is not {name} (disposition reject-or-quarantine, authority effect none)"

@[gaimua_req "GM-MUE-013"]
theorem nameProxy_refused (n : String) (h : n ∈ generalNames) : nameProxy n ≠ .ok () := fun hok => by
  have := req_ok hok
  simp_all

namespace Example

def world : String := "curves/F4"
def a : ProxyKey := ⟨world, ["C", "Jac(C)"], ["canonical"], "degree<=2"⟩
def b : ProxyKey := ⟨world, ["C", "Jac(C)"], ["canonical", "correspondence:1"], "degree<=3"⟩
def cache : Cache String := [(a, "End(A)")]

/-- Proxies A and B of §39.10 have different identities. -/
@[gaimua_req "GM-MUE-012"]
theorem example_distinct : a ≠ b := by decide

/-- The result about A is found under A, is not returned for B, and is not found under the curve's identity. -/
@[gaimua_req "GM-MUE-012"]
theorem example_cache : (lookup cache (.proxy a)).toOption = some "End(A)" ∧ (lookup cache (.proxy b)).toOption = none ∧
    (lookup cache (.object world "C")).toOption = none := by
  decide +kernel

end Example

/-! ## §39.3, §39.4 Signatures and queries -/

inductive SigAxis where
  | geometric | cohomological | representation
  deriving DecidableEq, Repr

def SigAxis.tag : SigAxis → String
  | .geometric => "geometric" | .cohomological => "cohomological" | .representation => "representation"

/-- The axis each registered quantity is observed on (§39.3). -/
def quantityAxis (q : String) : Option SigAxis :=
  if ["object-class", "dimension", "components", "strata", "correspondences", "incidence", "base"].contains q then
    some .geometric
  else if ["realisation-dimension", "betti-number", "filtration", "weight"].contains q then some .cohomological
  else if ["character", "action", "representation-rank"].contains q then some .representation
  else none

structure Signature where
  axis : SigAxis
  quantity : String
  intrinsic : Bool
  source : String
  method : String
  deriving DecidableEq, Repr

@[gaimua_req "GM-MUE-033"]
def checkSignature (s : Signature) : J Unit := do
  req (quantityAxis s.quantity == some s.axis) "F-MUE-SIGNATURE-AXES-MERGED" "axis"
    s!"{s.quantity} is not observed on the {s.axis.tag} axis"
  req (!s.source.isEmpty && !s.method.isEmpty) "F-MUE-SIGNATURE-AXES-MERGED" "source"
    "a signature value carries its source and its method of acquisition"

@[gaimua_req "GM-MUE-033"]
theorem checkSignature_sound (s : Signature) (h : checkSignature s = .ok ()) :
    quantityAxis s.quantity = some s.axis ∧ s.source ≠ "" ∧ s.method ≠ "" := by
  unfold checkSignature at h
  obtain ⟨h1, h2⟩ := req_bind_ok h
  have h2 := req_ok h2
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, String.isEmpty_eq_false_iff] at h2
  exact ⟨by simpa using h1, by simpa using h2.1, by simpa using h2.2⟩

/-- What an equivalence, identity of denotation or reconstruction is concluded from. -/
inductive Conclusion where
  | fromTheorem (receipt : String)
  | fromObservations (signatures : Nat)
  | fromEqualValues (kind : String)
  | fromSimilarSignatures
  deriving DecidableEq, Repr

/-- Accumulated observations reach no equivalence, and equal dimensions, weights, ranks or character values, and
similar signatures, imply none. -/
@[gaimua_req "GM-MUE-033" "GM-MUE-034"]
def conclude : Conclusion → J Unit
  | .fromTheorem r => req (!r.isEmpty) "F-MUE-SIMILARITY-AS-IDENTITY" "basis" "a theorem names its receipt"
  | .fromObservations n => refuse "F-MUE-SIGNATURE-AXES-MERGED" "observations"
      s!"{n} agreeing observations are a comparison, not an equivalence or a reconstruction"
  | .fromEqualValues k => refuse "F-MUE-SIMILARITY-AS-IDENTITY" "basis" s!"equal {k} do not imply equivalence"
  | .fromSimilarSignatures => refuse "F-MUE-SIMILARITY-AS-IDENTITY" "basis" "similarity is a reason to ask a question"

@[gaimua_req "GM-MUE-033" "GM-MUE-034"]
theorem conclude_sound (c : Conclusion) (h : conclude c = .ok ()) : ∃ r, c = .fromTheorem r ∧ r ≠ "" := by
  cases c with
  | fromTheorem r => exact ⟨r, rfl, by simpa using req_ok h⟩
  | _ => simp_all [conclude, refuse]

/-- The aspects a query may compare (§39.4). -/
def aspects : List String :=
  ["geometric-construction", "cohomological-dimensions", "filtrations", "representation-behaviour",
   "correspondence-pattern", "factorization-shape"]

/-- A query declares its aspect; a signature presented as complete covers every field its schema requires; a motif is
called an invariant only once validated. -/
@[gaimua_req "GM-MUE-034"]
def checkQuery (aspect : String) : J Unit :=
  req (aspects.contains aspect) "F-MUE-SIMILARITY-AS-IDENTITY" "aspect" "\"find similar objects\" is not a query"

@[gaimua_req "GM-MUE-034"]
def presentComplete (required covered : List String) : J Unit :=
  req (required.all covered.contains) "F-MUE-SIMILARITY-AS-IDENTITY" "completeness"
    s!"a partial signature is not complete: {required.filter (!covered.contains ·)} are missing"

@[gaimua_req "GM-MUE-034"]
def callInvariant (validationReceipt : Option String) : J Unit :=
  req (validationReceipt.any (!·.isEmpty)) "F-MUE-SIMILARITY-AS-IDENTITY" "invariant"
    "a heuristic motif is not an invariant before it is validated"

/-! ## §39.5 Transport -/

inductive Direction where
  | forward | reverse
  deriving DecidableEq, Repr

/-- `SubstrateTransport` (§39.8), as received: an omitted element is `none`. -/
structure Transport where
  capabilities : Option (List String)
  direction : Option Direction
  preserved : Option (List String)
  lost : Option (List String)
  unknown : Option (List String)
  forbidden : Option (List String)
  inverseDeclared : Bool
  deriving DecidableEq, Repr

@[gaimua_req "GM-MUE-014"]
def checkTransport (t : Transport) : J Unit := do
  req t.capabilities.isSome "F-MUE-TRANSPORT-UNDECLARED" "capabilities" "a transport declares its capabilities"
  req t.direction.isSome "F-MUE-TRANSPORT-UNDECLARED" "direction" "a transport declares its direction"
  req t.preserved.isSome "F-MUE-TRANSPORT-UNDECLARED" "preserved" "a transport declares what it preserves"
  req t.lost.isSome "F-MUE-TRANSPORT-UNDECLARED" "lost" "a transport declares what it loses"
  req t.unknown.isSome "F-MUE-TRANSPORT-UNDECLARED" "unknown" "a transport declares its unknowns"
  req t.forbidden.isSome "F-MUE-TRANSPORT-UNDECLARED" "forbidden_operations"
    "a transport declares its forbidden operations"

@[gaimua_req "GM-MUE-014"]
theorem checkTransport_sound (t : Transport) (h : checkTransport t = .ok ()) :
    t.capabilities.isSome ∧ t.direction.isSome ∧ t.preserved.isSome ∧ t.lost.isSome ∧ t.unknown.isSome ∧
      t.forbidden.isSome := by
  unfold checkTransport at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  obtain ⟨h3, h⟩ := req_bind_ok h
  obtain ⟨h4, h⟩ := req_bind_ok h
  obtain ⟨h5, h⟩ := req_bind_ok h
  exact ⟨h1, h2, h3, h4, h5, req_ok h⟩

/-- Using a transport backwards requires a declared inverse; `NotDeclared` is never read as invertible. -/
@[gaimua_req "GM-MUE-014"]
def useInverse (t : Transport) : J Unit := do
  checkTransport t
  req t.inverseDeclared "F-MUE-INVERSE-INFERRED" "inverse" "the inverse is not declared and is not inferred"

@[gaimua_req "GM-MUE-014"]
theorem inverse_sound (t : Transport) (h : useInverse t = .ok ()) : t.inverseDeclared = true := by
  unfold useInverse at h
  cases hc : checkTransport t with
  | error e => rw [hc] at h; cases h
  | ok u => rw [hc] at h; exact req_ok h

/-! ## §39.6 Idempotents (CANON-022) -/

/-- An idempotent candidate `aΔ + bz`, with the algebra it lives in presented by the matrices of `Δ` and `z` on an
`n`-dimensional module, its producer, and the checker certifying it. -/
structure IdemCandidate where
  n : Nat
  delta : LinAlg.Mat
  zed : LinAlg.Mat
  a : Rat
  b : Rat
  producer : String
  certifier : String
  deriving DecidableEq, Repr

def zero (n : Nat) : LinAlg.Mat := (List.range n).map fun _ => (List.range n).map fun _ => 0

/-- The algebra identity of §39.6: `Δ² = Δ`, `Δz = zΔ = z`, `z² = 0`, exactly. -/
def algebraIdentity (c : IdemCandidate) : Bool :=
  Motive.shapeOk c.delta c.n c.n && Motive.shapeOk c.zed c.n c.n && Motive.mm c.delta c.delta == c.delta &&
    Motive.mm c.delta c.zed == c.zed && Motive.mm c.zed c.delta == c.zed && Motive.mm c.zed c.zed == zero c.n

@[gaimua_req "GM-MUE-015"]
def certify (c : IdemCandidate) : J Unit := do
  req (c.certifier != c.producer && independent c.certifier) "F-MUE-IDEMPOTENT-SELF-CERTIFIED" "certifier"
    "an idempotent is certified by a checker independent of its producer"
  req (algebraIdentity c) "F-MOT-APPROX-PROJECTOR" "algebra_identity"
    "the presented algebra fails Δ² = Δ, Δz = zΔ = z, z² = 0"
  req (c.a * c.a == c.a && (2 * c.a - 1) * c.b == 0) "F-MOT-APPROX-PROJECTOR" "coefficient_profile"
    "the coefficient profile fails a² = a, (2a − 1)b = 0"

theorem coefficients_canon022 (a b : Rat) (h1 : a * a = a) (h2 : (2 * a - 1) * b = 0) :
    (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) := by
  have ha : a = 0 ∨ a = 1 := by
    have : a * (a - 1) = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with h | h
    · exact .inl h
    · exact .inr (by grind)
  rcases ha with rfl | rfl
  · left; refine ⟨rfl, ?_⟩; grind
  · right; refine ⟨rfl, ?_⟩; grind

/-- `(aΔ + bz)² = a²Δ + 2ab z` in the algebra, so `p² = p` exactly when `a² = a` and `(2a − 1)b = 0`. -/
theorem square_coefficients (a b : Rat) : (a * a = a ∧ 2 * a * b = b) ↔ (a * a = a ∧ (2 * a - 1) * b = 0) := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by grind⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by grind⟩

/-- A certified idempotent was certified by a checker other than its producer and outside GMUS, on an algebra whose
identity was verified, and it is `0` or `Δ` (CANON-022). -/
@[gaimua_req "GM-MUE-015"]
theorem certify_canon022 (c : IdemCandidate) (h : certify c = .ok ()) :
    c.certifier ≠ c.producer ∧ independent c.certifier = true ∧ algebraIdentity c = true ∧
      ((c.a = 0 ∧ c.b = 0) ∨ (c.a = 1 ∧ c.b = 0)) := by
  unfold certify at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  have h3 := req_ok h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  exact ⟨h1.1, h1.2, h2, coefficients_canon022 _ _ h3.1 h3.2⟩

/-! ## §39.7 Sealed failures and non-equivalence -/

inductive Sealed where
  | unknown | timeout | exhausted | unsupported | partial_ | stale | forkQuarantine
  deriving DecidableEq, Repr

def Sealed.all : List Sealed := [.unknown, .timeout, .exhausted, .unsupported, .partial_, .stale, .forkQuarantine]

def Sealed.tag : Sealed → String
  | .unknown => "UNKNOWN" | .timeout => "TIMEOUT" | .exhausted => "EXHAUSTED" | .unsupported => "UNSUPPORTED"
  | .partial_ => "PARTIAL" | .stale => "STALE" | .forkQuarantine => "FORK_QUARANTINE"

@[gaimua_req "GM-MUE-016"]
theorem Sealed.tag_injective (a b : Sealed) (h : a.tag = b.tag) : a = b := by
  cases a <;> cases b <;> simp_all [Sealed.tag]

/-- An interface reports all seven sealed failures, each as its own value. -/
@[gaimua_req "GM-MUE-016"]
def sealedInterface (report : List (Sealed × String)) : J Unit := do
  req (Sealed.all.all fun n => report.any (·.1 == n)) "F-MUE-FAILURE-TRANSLATED" "report"
    "each of the seven sealed failures is reported"
  req (distinct (report.map (·.2)) && distinct (report.map (·.1))) "F-MUE-FAILURE-TRANSLATED" "report"
    "two sealed failures are reported as one value"

@[gaimua_req "GM-MUE-016"]
theorem sealedInterface_sound (rep : List (Sealed × String)) (h : sealedInterface rep = .ok ()) :
    ∀ x ∈ rep, ∀ y ∈ rep, x.2 = y.2 → x.1 = y.1 := by
  unfold sealedInterface at h
  have h2 := req_ok (req_bind_ok h).2
  simp only [Bool.and_eq_true] at h2
  intro x hx y hy hxy
  rw [inj_of_nodup_map _ rep (distinct_nodup _ h2.1) x hx y hy hxy]

/-- A translation of one sealed failure into another is refused. -/
@[gaimua_req "GM-MUE-016"]
def translate (a b : Sealed) : J Unit :=
  req (a == b) "F-MUE-FAILURE-TRANSLATED" "failure" s!"{a.tag} is sealed and is not translated into {b.tag}"

/-- The non-collapse relations of a comparison (§39.7). -/
def nonCollapseKinds : List String :=
  ["not-known-equivalent", "inverse-unavailable", "reconstruction-unproved", "signature-incomplete",
   "similarity-in-coordinates-only", "worlds-distinct"]

/-- A comparison record carries its non-collapse layer as part of its representation. -/
@[gaimua_req "GM-MUE-035"]
def checkComparison (nonCollapse : Option (List String)) : J Unit :=
  match nonCollapse with
  | none => refuse "F-MUE-NON-COLLAPSE-ABSENT" "non_collapse" "a comparison records its non-collapse relations"
  | some ks => req (ks.all nonCollapseKinds.contains) "F-MUE-NON-COLLAPSE-ABSENT" "non_collapse"
      s!"the non-collapse relations are {nonCollapseKinds}"

/-- A preservation implication: under the proposed equivalence, the named component would have to agree. -/
structure Implication where
  component : String
  exact : Bool
  scope : String
  receipt : String
  deriving DecidableEq, Repr

/-- A difference in a component is recorded as a non-equivalence only with an exact, scoped preservation implication
for that component. -/
@[gaimua_req "GM-MUE-035"]
def nonEquivalence (component : String) (imp : Option Implication) : J Unit :=
  match imp with
  | none => refuse "F-MUE-DIFFERENCE-AS-NONEQUIVALENCE" "implication"
      "a difference is not a non-equivalence without a preservation implication"
  | some i => req (i.component == component && i.exact && !i.scope.isEmpty && !i.receipt.isEmpty)
      "F-MUE-DIFFERENCE-AS-NONEQUIVALENCE" "implication"
      "the implication is exact, scoped, receipted and about the distinguishing component"

@[gaimua_req "GM-MUE-035"]
theorem nonEquivalence_sound (c : String) (imp : Option Implication) (h : nonEquivalence c imp = .ok ()) :
    ∃ i, imp = some i ∧ i.component = c ∧ i.exact = true ∧ i.scope ≠ "" := by
  cases imp with
  | none => simp [nonEquivalence, refuse] at h
  | some i =>
    have := req_ok h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      String.isEmpty_eq_false_iff] at this
    exact ⟨i, rfl, this.1.1.1, this.1.1.2, by simpa using this.1.2⟩

end GaiMua.Universe.Substrate
