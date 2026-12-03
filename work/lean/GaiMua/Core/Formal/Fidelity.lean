module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Bytes.Sha256

/-!
# Chapter 68 and Problem 5: target fidelity, with a certificate and a checker

**The declared fragment.** A source statement is prenex with a hypothesis chain: a sequence of quantifiers over
named sorts, hypotheses and a conclusion, each an atomic relation (a source word applied to terms built from
variables, numerals and function words), with a source locator (`SStmt`). **The declared library** lists, for each
source word, the Lean constant that formalises it, with its kind and arity (`LibEntry`); the library is the
"declared library" of Problem 5 and is fixed by the request.

**The certificate** (`Certificate`): the source statement with its locator, the formal target (a proposition of the
formal fragment `NProp`, with named binders), the declared map of definitions (source word ↦ Lean constant) and the
relation claimed. **The checker** (`checkCertificate`, ring R1): every word of the source is mapped once, the map
agrees with the declared library entry for that word (kind and arity included), and the canonical form of the
compiled source equals the canonical form of the target. The canonical representation is declared: binders by
de Bruijn index (renaming is not a difference), and the premises of each implication chain sorted (their order is
not a difference). A misformalisation — quantifier order, a lost or added hypothesis, a changed definition, a changed
domain, a changed conclusion — changes the canonical form or breaks the map, and is refused; `diagnose` names which.

**The theorems.** `checkCertificate_sound`: an accepted certificate's target has the canonical form of the compiled
source, under a map that agrees with the library. `checkCertificate_complete`: conversely, a certificate whose map
agrees with the library and whose target has the compiled source's canonical form is accepted — so the checker
accepts every faithful pair of the fragment, and rejects exactly the others.

**The Lean bridge** (§68.5–§68.7). The target is rendered to Lean syntax from its canonical form (`render`), and the
seal is the SHA-256 of those canonical bytes (`targetSeal`). A proof is checked by the kernel's `check` method, whose
receipt carries the SHA-256 of the statement it checked; a receipt binds to a certificate only when that digest is the
certificate's seal (`bindReceipt_sound`): a checked proof of another statement is evidence about the wrong formula.
The remaining clauses of Chapter 68 — the nine relations and their columns, decoders, round-trip equality, policy
precommitment, adapter profiles, the four faces, unverified assertions, the pair, weaker relations — are judged
below.
-/

@[expose] public section

namespace GaiMua.Formal.Fidelity

open Check Identity Universe

/-! ## The formal fragment and its canonical form -/

inductive NTerm where
  | v (name : String)
  | lit (n : Nat)
  | c0 (const : String)
  | c1 (const : String) (a : NTerm)
  | c2 (const : String) (a b : NTerm)
  deriving DecidableEq, Repr

inductive NProp where
  | pred (const : String) (args : List NTerm)
  | eq (a b : NTerm)
  | not (p : NProp)
  | and (p q : NProp)
  | imp (p q : NProp)
  | all (x ty : String) (body : NProp)
  | ex (x ty : String) (body : NProp)
  deriving DecidableEq, Repr

/-- The canonical term: bound variables by de Bruijn index, free variables by name. -/
inductive DTerm where
  | bv (i : Nat)
  | fv (name : String)
  | lit (n : Nat)
  | c0 (const : String)
  | c1 (const : String) (a : DTerm)
  | c2 (const : String) (a b : DTerm)
  deriving DecidableEq, Repr

inductive DProp where
  | pred (const : String) (args : List DTerm)
  | eq (a b : DTerm)
  | not (p : DProp)
  | and (p q : DProp)
  | imp (p q : DProp)
  | all (ty : String) (body : DProp)
  | ex (ty : String) (body : DProp)
  deriving DecidableEq, Repr

def DTerm.key : DTerm → String
  | .bv i => s!"#{i}"
  | .fv n => s!"${n}"
  | .lit n => s!"{n}"
  | .c0 k => k
  | .c1 k a => s!"{k}({a.key})"
  | .c2 k a b => s!"{k}({a.key},{b.key})"

def DProp.key : DProp → String
  | .pred k args => s!"P:{k}(" ++ String.intercalate "," (args.map DTerm.key) ++ ")"
  | .eq a b => s!"E({a.key},{b.key})"
  | .not p => s!"N({p.key})"
  | .and p q => s!"A({p.key},{q.key})"
  | .imp p q => s!"I({p.key},{q.key})"
  | .all t b => s!"F:{t}.{b.key}"
  | .ex t b => s!"X:{t}.{b.key}"

def canonTerm (scope : List String) : NTerm → DTerm
  | .v x => match scope.idxOf? x with
    | some i => .bv i
    | none => .fv x
  | .lit n => .lit n
  | .c0 k => .c0 k
  | .c1 k a => .c1 k (canonTerm scope a)
  | .c2 k a b => .c2 k (canonTerm scope a) (canonTerm scope b)

/-- Collect the premises of an implication chain. -/
def chain : NProp → List NProp × NProp
  | .imp p q => let (ps, c) := chain q; (p :: ps, c)
  | p => ([], p)

def insertKey (p : DProp) : List DProp → List DProp
  | [] => [p]
  | q :: qs => if decide (p.key ≤ q.key) then p :: q :: qs else q :: insertKey p qs

def sortPremises (ps : List DProp) : List DProp := ps.foldr insertKey []

def NProp.size : NProp → Nat
  | .pred _ _ | .eq _ _ => 1
  | .not p => p.size + 1
  | .and p q | .imp p q => p.size + q.size + 1
  | .all _ _ b | .ex _ _ b => b.size + 1

/-- The canonical form: de Bruijn binders, implication chains with their premises sorted. -/
def canon (scope : List String) : Nat → NProp → DProp
  | 0, _ => .pred "⊥" []
  | _ + 1, .pred k args => .pred k (args.map (canonTerm scope))
  | _ + 1, .eq a b => .eq (canonTerm scope a) (canonTerm scope b)
  | n + 1, .not p => .not (canon scope n p)
  | n + 1, .and p q => .and (canon scope n p) (canon scope n q)
  | n + 1, .imp p q =>
    let (ps, c) := chain (.imp p q)
    (sortPremises (ps.map (canon scope n))).foldr .imp (canon scope n c)
  | n + 1, .all x t b => .all t (canon (x :: scope) n b)
  | n + 1, .ex x t b => .ex t (canon (x :: scope) n b)

def canonical (p : NProp) : DProp := canon [] (p.size + 1) p

/-! ## The declared fragment of source statements -/

/-- A source term: a variable, a numeral, or a function word of arity one or two applied to terms. -/
inductive STerm where
  | v (name : String)
  | lit (n : Nat)
  | f1 (word : String) (a : STerm)
  | f2 (word : String) (a b : STerm)
  deriving DecidableEq, Repr

structure SAtom where
  word : String
  args : List STerm
  deriving DecidableEq, Repr

inductive Quant where
  | forall_ | exists_
  deriving DecidableEq, Repr

structure SStmt where
  locator : String
  quantifiers : List (Quant × String × String)
  hypotheses : List SAtom
  conclusion : SAtom
  deriving DecidableEq, Repr

/-- A library entry: the source word, the Lean constant formalising it, its kind (`sort`, `relation`, `function`,
`equality`) and its arity. -/
structure LibEntry where
  word : String
  const : String
  kind : String
  arity : Nat
  deriving DecidableEq, Repr

abbrev DefMap := List (String × String)

def lookupConst (m : DefMap) (w : String) : String := (m.lookup w).getD ("?" ++ w)

def compileTerm (m : DefMap) : STerm → NTerm
  | .v x => .v x
  | .lit n => .lit n
  | .f1 w a => .c1 (lookupConst m w) (compileTerm m a)
  | .f2 w a b => .c2 (lookupConst m w) (compileTerm m a) (compileTerm m b)

def compileAtom (m : DefMap) (lib : List LibEntry) (a : SAtom) : NProp :=
  if (lib.find? (·.word == a.word)).any (·.kind == "equality") then
    match a.args with
    | [x, y] => .eq (compileTerm m x) (compileTerm m y)
    | _ => .pred (lookupConst m a.word) (a.args.map (compileTerm m))
  else .pred (lookupConst m a.word) (a.args.map (compileTerm m))

/-- Compile a source statement through the map: the quantifier prefix over the mapped sorts, then the hypothesis
chain, then the conclusion. -/
def compile (m : DefMap) (lib : List LibEntry) (s : SStmt) : NProp :=
  let body := s.hypotheses.foldr (fun h acc => .imp (compileAtom m lib h) acc) (compileAtom m lib s.conclusion)
  s.quantifiers.foldr (fun (q, x, sort) acc => match q with
    | .forall_ => .all x (lookupConst m sort) acc
    | .exists_ => .ex x (lookupConst m sort) acc) body

/-- The words a source statement uses, with the kind and arity of each use. -/
def termWords : STerm → List (String × String × Nat)
  | .v _ | .lit _ => []
  | .f1 w a => (w, "function", 1) :: termWords a
  | .f2 w a b => (w, "function", 2) :: (termWords a ++ termWords b)

def atomWords (a : SAtom) : List (String × String × Nat) :=
  (a.word, "relation", a.args.length) :: a.args.flatMap termWords

def words (s : SStmt) : List (String × String × Nat) :=
  s.quantifiers.map (fun (_, _, sort) => (sort, "sort", 0)) ++ (s.hypotheses ++ [s.conclusion]).flatMap atomWords

/-- A use agrees with its library entry: the map gives the entry's constant; the kinds agree (an equality is a
binary relation); the arities agree. -/
def useOk (lib : List LibEntry) (m : DefMap) (u : String × String × Nat) : Bool :=
  match lib.find? (·.word == u.1) with
  | none => false
  | some e => m.lookup u.1 == some e.const && e.arity == u.2.2 &&
      (e.kind == u.2.1 || (e.kind == "equality" && u.2.1 == "relation"))

/-- The map names each word once. -/
def mapOk (m : DefMap) : Bool := distinct (m.map (·.1))

/-! ## The certificate and its checker (Problem 5) -/

structure Certificate where
  source : SStmt
  target : NProp
  map : DefMap
  relation : String
  deriving DecidableEq, Repr

/-- The number of premises under the quantifier prefix. -/
def premisesOf : DProp → Nat
  | .all _ b | .ex _ b => premisesOf b
  | .imp _ q => premisesOf q + 1
  | _ => 0

/-- The quantifier prefix (`true` for a universal) and the body under it. -/
def quantPrefix : DProp → List (Bool × String) × DProp
  | .all t b => let (ps, r) := quantPrefix b; ((true, t) :: ps, r)
  | .ex t b => let (ps, r) := quantPrefix b; ((false, t) :: ps, r)
  | p => ([], p)

/-- What differs, for the refusal; the verdict itself is `checkCertificate`'s. -/
def diagnose (lib : List LibEntry) (cert : Certificate) : String :=
  match (words cert.source).find? (!useOk lib cert.map ·) with
  | some (w, _, _) => s!"changed-definition: {w} is not mapped as the declared library maps it"
  | none =>
    let (qc, bc) := quantPrefix (canonical (compile cert.map lib cert.source))
    let (qt, bt) := quantPrefix (canonical cert.target)
    if qc.map (·.2) != qt.map (·.2) then "changed-domain"
    else if qc != qt then
      if (qc.filter (·.1)).length == (qt.filter (·.1)).length then "quantifier-order" else "changed-quantifier"
    else
      let ps := premisesOf bc
      let qs := premisesOf bt
      if ps > qs then "hypothesis-loss" else if ps < qs then "hypothesis-added" else "changed-hypothesis-or-conclusion"

@[gaimua_req "GM-FML-012" "GM-FML-013"]
def checkCertificate (lib : List LibEntry) (cert : Certificate) : J Unit := do
  req (!cert.source.locator.isEmpty) "F-FID-SIMILARITY-SCORE" "source_claim_ref" "the certificate binds a source locator"
  req (cert.relation == "exact-canonicalisation") "F-FID-RELATION-ABSENT" "relation"
    "the checker certifies the relation exact canonicalisation (the target modulo the declared canonical representation)"
  req (mapOk cert.map && (words cert.source).all (useOk lib cert.map)) "F-FID-CONSEQUENCE-EXCEEDED" "definitions"
    (diagnose lib cert)
  req (canonical (compile cert.map lib cert.source) == canonical cert.target) "F-FID-CONSEQUENCE-EXCEEDED" "target"
    (diagnose lib cert)

/-- An accepted certificate: its target has the canonical form of the compiled source, under a map that names each
word once and agrees with the declared library on every use. -/
@[gaimua_req "GM-FML-012" "GM-FML-013"]
theorem checkCertificate_sound (lib : List LibEntry) (cert : Certificate) (h : checkCertificate lib cert = .ok ()) :
    canonical cert.target = canonical (compile cert.map lib cert.source) ∧ mapOk cert.map = true ∧
      ∀ u ∈ words cert.source, useOk lib cert.map u = true := by
  unfold checkCertificate at h
  obtain ⟨_, h⟩ := req_bind_ok h
  obtain ⟨_, h⟩ := req_bind_ok h
  obtain ⟨h3, h⟩ := req_bind_ok h
  have h4 := req_ok h
  simp only [Bool.and_eq_true, List.all_eq_true] at h3
  exact ⟨(beq_iff_eq.mp h4).symm, h3.1, h3.2⟩

/-- The checker is complete for the fragment: a faithful certificate is accepted. -/
@[gaimua_req "GM-FML-012" "GM-FML-013"]
theorem checkCertificate_complete (lib : List LibEntry) (cert : Certificate) (hl : cert.source.locator ≠ "")
    (hr : cert.relation = "exact-canonicalisation") (hm : mapOk cert.map = true)
    (hu : ∀ u ∈ words cert.source, useOk lib cert.map u = true)
    (hc : canonical cert.target = canonical (compile cert.map lib cert.source)) : checkCertificate lib cert = .ok () := by
  have e1 : (!cert.source.locator.isEmpty) = true := by simpa using hl
  have e2 : (mapOk cert.map && (words cert.source).all (useOk lib cert.map)) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true]; exact ⟨hm, hu⟩
  have e3 : (canonical (compile cert.map lib cert.source) == canonical cert.target) = true := by
    rw [hc]; exact beq_self_eq_true _
  have e4 : (cert.relation == "exact-canonicalisation") = true := by rw [hr]; rfl
  simp only [checkCertificate, req, e1, e2, e3, e4, ↓reduceIte, bind, Except.bind]

/-! ## The Lean bridge -/

def renderTerm (depth : Nat) : DTerm → String
  | .bv i => s!"x{depth - 1 - i}"
  | .fv n => n
  | .lit n => s!"{n}"
  | .c0 k => k
  | .c1 k a => s!"({k} {renderTerm depth a})"
  | .c2 k a b => s!"({k} {renderTerm depth a} {renderTerm depth b})"

/-- The canonical Lean rendering of a canonical proposition: binder `xᵢ` at depth `i`. -/
def render (depth : Nat) : DProp → String
  | .pred k [] => k
  | .pred k args => "(" ++ k ++ " " ++ String.intercalate " " (args.map (renderTerm depth)) ++ ")"
  | .eq a b => s!"({renderTerm depth a} = {renderTerm depth b})"
  | .not p => s!"(¬ {render depth p})"
  | .and p q => s!"({render depth p} ∧ {render depth q})"
  | .imp p q => s!"({render depth p} → {render depth q})"
  | .all t b => s!"(∀ (x{depth} : {t}), {render (depth + 1) b})"
  | .ex t b => s!"(∃ (x{depth} : {t}), {render (depth + 1) b})"

def leanStatement (p : NProp) : String := render 0 (canonical p)

/-- The seal: the SHA-256 of the canonical Lean bytes — the digest the kernel's `check` reports for its statement. -/
def targetSeal (p : NProp) : String := Hex.encode (Sha256.hash (leanStatement p).toUTF8)

/-- Two renderings of one target have one seal: the seal is a function of the canonical form. -/
@[gaimua_req "GM-FML-017"]
theorem seal_canonical (p q : NProp) (h : canonical p = canonical q) : targetSeal p = targetSeal q := by
  simp [targetSeal, leanStatement, h]

/-- A kernel receipt binds to a certificate only when the statement it checked is the certificate's sealed target,
the proof was accepted, and its axioms are the admitted ones. -/
@[gaimua_req "GM-FML-017" "GM-FML-021"]
def bindReceipt (cert : Certificate) (outcome statementDigest : String) (axioms : List String) : J Unit := do
  req (outcome == "Success") "F-FID-UNCHECKED-AS-VERIFIED" "evidence_face" "the kernel did not accept the proof"
  req (statementDigest == targetSeal cert.target) "F-FID-CONSEQUENCE-EXCEEDED" "formal_target_digest"
    "a checked proof of another statement is evidence about the wrong formula"
  req (axioms.all ["propext", "Classical.choice", "Quot.sound"].contains) "F-FID-CONSEQUENCE-EXCEEDED" "axioms"
    "the proof uses an axiom outside the admitted set"

@[gaimua_req "GM-FML-017" "GM-FML-021"]
theorem bindReceipt_sound (cert : Certificate) (o d : String) (ax : List String) (h : bindReceipt cert o d ax = .ok ()) :
    o = "Success" ∧ d = targetSeal cert.target := by
  unfold bindReceipt at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨h2, _⟩ := req_bind_ok h
  exact ⟨by simpa using h1, by simpa using h2⟩

/-! ## §68.2–§68.8 The other judgments -/

def relations : List String :=
  ["exact-canonicalisation", "definitional-equivalence", "proved-equivalence", "one-way-sound-reduction",
   "equisatisfiability", "conservative-extension", "bounded-approximation", "heuristic-correspondence", "failure"]

/-- The permitted column of each relation (§68.2). -/
def permitted : String → String → Bool
  | "exact-canonicalisation", c => c == "same-target"
  | "definitional-equivalence", c => c == "same-proposition-in-environment"
  | "proved-equivalence", c => c == "either-proved-direction"
  | "one-way-sound-reduction", c => c == "licensed-direction"
  | "equisatisfiability", c => c == "satisfiability-in-proved-direction"
  | "conservative-extension", c => c == "source-fragment-consequence"
  | "bounded-approximation", c => c == "within-envelope"
  | "heuristic-correspondence", c => c == "proposal"
  | _, _ => false

@[gaimua_req "GM-FML-013"]
def drawConsequence (relation consequence support : String) : J Unit := do
  req (relations.contains relation && !support.isEmpty) "F-FID-RELATION-ABSENT" "relation"
    "a record names one relation of the taxonomy with its support"
  req (permitted relation consequence) "F-FID-CONSEQUENCE-EXCEEDED" "consequence"
    s!"{consequence} is outside the permitted column of {relation}"

@[gaimua_req "GM-FML-014"]
def decodedWitness (relation : String) (decoderEvidence : String) (readAsRefutation : Bool) : J Unit := do
  req (relation != "equisatisfiability" || !decoderEvidence.isEmpty) "F-FID-WITNESS-UNDECODED" "decoder"
    "a decoded witness needs checked decoder evidence"
  req (relation != "failure" || !readAsRefutation) "F-FID-FAILURE-AS-REFUTATION" "verdict"
    "a mismatch, unsupported or unresolved verdict is not a refutation"

@[gaimua_req "GM-FML-015"]
def roundTripEquality (notion : String) (basis : String) : J Unit :=
  req (["definitional", "proved-equivalence", "isomorphism-with-transport"].contains notion && basis != "printed-identical")
    "F-FID-PRINTED-AS-EQUAL" "equality" "round-trip equality names its notion; identical printed forms establish none"

/-- The policy was sealed before the result existed, and has not changed since. -/
@[gaimua_req "GM-FML-016"]
def policyPrecommitted (sealedAt resultAt : Nat) (sealedDigest currentDigest : String) : J Unit :=
  req (sealedAt < resultAt && sealedDigest == currentDigest) "F-FID-POLICY-RELAXED" "policy_seal"
    "the fidelity policy is sealed before the backend result and is not relaxed after"

@[gaimua_req "GM-FML-017"]
def sealOver (carrier : String) : J Unit :=
  req (carrier == "canonical-bytes") "F-FID-SEAL-ON-RENDERING" "seal" "a target seal is taken over canonical bytes, not a rendering"

@[gaimua_req "GM-FML-018"]
def checkProfile (supported : List String) (unsupported : Option (List String)) (request : List (String × String)) :
    J Unit := do
  req (!supported.isEmpty && unsupported.isSome) "F-FID-FRAGMENT-UNDECLARED" "profile"
    "an adapter profile declares its supported fragment and its unsupported constructs"
  req (["source_target", "fidelity_policy", "adapter_profile", "environment", "budget"].all fun k =>
      (request.lookup k).any (!·.isEmpty)) "F-FID-FRAGMENT-UNDECLARED" "request"
    "a formalisation request binds the source target, the policy, the profile, the environment and the budget"

/-- A transaction: the four faces, each present or absent; closed only with all four. -/
@[gaimua_req "GM-FML-019" "GM-FML-020"]
def transaction (sourceFace backendFace : Bool) (evidence : Option String) (checkerProfile : Option String)
    (scopeFace : Bool) : J String := do
  req (sourceFace && backendFace && scopeFace) "F-FID-FACE-MISSING" "faces" "a transaction missing a face fails closed"
  match evidence, checkerProfile with
  | none, _ => .ok "unverified-backend-assertion"
  | some _, none => .ok "uninterpreted-bytes"
  | some _, some _ => .ok "closed"

/-- What a normalised result may assert: a consequence the relation permits and the native judgment accepted. -/
@[gaimua_req "GM-FML-021" "GM-FML-022"]
def normalisedResult (relation consequence : String) (checkerRan accepted : Bool) (wording : String) : J String := do
  if !checkerRan then
    req (wording == "unverified-backend-claim") "F-FID-UNCHECKED-AS-VERIFIED" "wording"
      "where the checker did not run, the result is an unverified backend claim, whatever the backend's wording"
    .ok "unverified-backend-claim"
  else
    req (accepted && permitted relation consequence) "F-FID-HALF-LICENSED" "consequence"
      "the result asserts only what the relation and the native judgment jointly license"
    .ok consequence

@[gaimua_req "GM-FML-021"]
theorem normalisedResult_sound (r c : String) (ran acc : Bool) (w res : String) (h : normalisedResult r c ran acc w = .ok res)
    (hr : ran = true) : acc = true ∧ permitted r c = true ∧ res = c := by
  subst hr
  unfold normalisedResult at h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  simp only [Bool.and_eq_true] at h1
  cases h
  exact ⟨h1.1, h1.2, rfl⟩

/-- An unestablished relation is recorded as a typed obligation; an establishable weaker one does not stand for it. -/
@[gaimua_req "GM-FML-023"]
def claimRelation (required established : String) (recordedAs residual : String) : J Unit :=
  req (required == established || (recordedAs == "obligation" && !residual.isEmpty)) "F-FID-WEAKER-SUBSTITUTED"
    "relation" s!"{established} does not stand for the required {required}; the obligation is recorded with its residual"

end GaiMua.Formal.Fidelity
