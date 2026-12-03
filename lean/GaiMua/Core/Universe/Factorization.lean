module

public import GaiMua.Core.Universe.Floor
public import GaiMua.Core.Universe.Limits
public import GaiMua.Core.Math.Motive

/-!
# Chapter 41: MUF-H, bounded universal factorization

* **Pinning** (`[GM-MUE-022]`). A request pins its subject (a floor presentation), coefficient profile, competitor
  class, identity strength, resource bound and constraints; an unpinned field is refused by name
  (`checkRequest_sound`).
* **Class-relative results** (`[GM-MUE-023]`). A result is never recorded as a universal property; a success is scoped
  to the competitor class actually searched and carries a witness for every competitor of it (`checkResult_sound`).
  On a finite category the class "every cone over the diagram" is enumerated completely (`Limits.mem_cones`), and the
  universal property itself is then established, separately, by the certificate checker of Problem 6
  (`Limits.checkLimit_sound`): the establishing argument, not the search, carries the status.
* **Ceilings** (`[GM-MUE-024]`). A result carries the ceiling of its method; a derived result is within the ceiling
  of every antecedent (`derive_sound`).
* **Outcomes** (`[GM-MUE-025]`). Exactly one of the six outcomes; a timeout reports the fraction covered; a
  counterexample carries its obstruction. `searchLimit` runs a bounded search on a finite category and returns
  `Success` with witnesses, `Counterexample` with the failing competitor, or `Timeout` with its coverage
  (`searchLimit_outcomes`).
* **The facade** (`[GM-MUE-036]`). A facade statement resolves to its proxy, endomorphism, equality relation and exact
  check; the exact check is recomputed (ALG-045); a numerical near-idempotent, a timeout read as no projector, and a
  splitting, image or motive inferred from the check are refused.
* **Attempts** (`[GM-MUE-037]`). An attempt is recorded once with one of seven disjoint dispositions, certified by a
  checker other than its proposer and solver; a timeout is never rewritten as nonexistence, a finite witness is never
  claimed beyond its scope, and a divergent replay is recorded beside the attempt (`replay_preserves`).
-/

@[expose] public section

namespace GaiMua.Universe.Factorization

open Check Identity Universe

/-! ## §41.1 The request -/

/-- `FactorizationRequest` (§41.7), as received. -/
structure Request where
  subject : Option Floor.Presentation
  coefficientProfile : Option String
  competitorClass : Option String
  identityStrength : Option String
  resourceBound : Option Nat
  constraints : Option (List String)
  deriving DecidableEq, Repr

def strengths : List String := ["Equality", "Isomorphism", "Equivalence", "Comparable"]

@[gaimua_req "GM-MUE-022"]
def checkRequest (reg : Floor.Registry) (r : Request) : J Unit := do
  let some s := r.subject | refuse "F-MUF-UNPINNED" "subject" "the subject is not pinned"
  req (r.coefficientProfile.any (!·.isEmpty)) "F-MUF-UNPINNED" "coefficient_profile" "the coefficient profile is not pinned"
  req (r.competitorClass.any (!·.isEmpty)) "F-MUF-UNPINNED" "competitor_class" "the competitor class is not pinned"
  req (r.identityStrength.any strengths.contains) "F-MUF-UNPINNED" "identity_strength" "the identity strength is not pinned"
  req (r.resourceBound.any (· > 0)) "F-MUF-UNPINNED" "resource_bound" "the resource bound is not pinned"
  req r.constraints.isSome "F-MUF-UNPINNED" "constraints" "the constraints are not given"
  match Floor.checkPresentation reg s with
  | .ok () => .ok ()
  | .error e => refuse "F-MUF-SUBJECT-OFF-FLOOR" "subject" e.detail

theorem any_isSome {α : Type} {p : α → Bool} {o : Option α} (h : o.any p = true) : o.isSome = true := by
  cases o <;> simp_all

/-- An admitted request has all five fields pinned and its subject on the floor. -/
@[gaimua_req "GM-MUE-022"]
theorem checkRequest_sound (reg : Floor.Registry) (r : Request) (h : checkRequest reg r = .ok ()) :
    (∃ s, r.subject = some s ∧ Floor.checkPresentation reg s = .ok ()) ∧ r.coefficientProfile.isSome ∧
      r.competitorClass.isSome ∧ r.identityStrength.isSome ∧ r.resourceBound.isSome := by
  unfold checkRequest at h
  cases hs : r.subject with
  | none => simp [hs, refuse] at h
  | some s =>
    simp only [hs] at h
    obtain ⟨h1, h⟩ := req_bind_ok h
    obtain ⟨h2, h⟩ := req_bind_ok h
    obtain ⟨h3, h⟩ := req_bind_ok h
    obtain ⟨h4, h⟩ := req_bind_ok h
    obtain ⟨_, h⟩ := req_bind_ok h
    refine ⟨⟨s, rfl, ?_⟩, ?_, ?_, ?_, ?_⟩
    · split at h
      · assumption
      · simp [refuse] at h
    · exact any_isSome h1
    · exact any_isSome h2
    · exact any_isSome h3
    · exact any_isSome h4

/-! ## §41.3, §41.4 Outcomes, results and ceilings -/

/-- The six outcomes of Chapter 8, specialised (§41.4). -/
inductive Outcome where
  | success | counterexample | refusal | unknown | timeout | internalFailure
  deriving DecidableEq, Repr

def Outcome.all : List Outcome := [.success, .counterexample, .refusal, .unknown, .timeout, .internalFailure]

def Outcome.tag : Outcome → String
  | .success => "Success" | .counterexample => "Counterexample" | .refusal => "Refusal" | .unknown => "Unknown"
  | .timeout => "Timeout" | .internalFailure => "InternalFailure"

/-- Exactly one outcome: a composite wire value naming two outcomes is refused. -/
@[gaimua_req "GM-MUE-025"]
def Outcome.ofWire (s : String) : J Outcome :=
  match Outcome.all.find? (·.tag == s) with
  | some o => .ok o
  | none => refuse "F-MUF-OUTCOME-MERGED" "outcome" s!"{s} is not exactly one of the six outcomes"

@[gaimua_req "GM-MUE-025"]
theorem Outcome.tag_injective (a b : Outcome) (h : a.tag = b.tag) : a = b := by
  cases a <;> cases b <;> simp_all [Outcome.tag]

/-- The ceiling each method may support (§41.3): a bounded search supports `R`. -/
def methodCeiling : String → List Status
  | "bounded-search" => [.R]
  | "exhaustive-checked-enumeration" => [.R]
  | _ => []

/-- `FactorizationResult` (§41.7), as received. -/
structure Result where
  outcome : Outcome
  method : String
  witnesses : List (String × String)
  obstruction : Option String
  covered : Option (Nat × Nat)
  scope : String
  ceiling : Option Status
  isUniversal : Bool
  deriving DecidableEq, Repr

/-- A result is class-relative, carries its method's ceiling, and has the fields its outcome requires. -/
@[gaimua_req "GM-MUE-023" "GM-MUE-024" "GM-MUE-025"]
def checkResult (competitorClass : String) (classSize : Nat) (r : Result) : J Unit := do
  req (!r.isUniversal) "F-MUF-WITNESS-AS-UNIVERSAL" "is_universal"
    "a factorization result is class-relative; is_universal is fixed False"
  req (r.scope == competitorClass) "F-MUF-CLASS-UNSCOPED" "scope" "the result is scoped to the competitor class searched"
  match r.ceiling with
  | none => refuse "F-MUF-CEILING-ABSENT" "non_promotion_ceiling" "a result carries its non-promotion ceiling"
  | some c =>
    req (within (methodCeiling r.method) c) "F-MUF-CEILING-ABSENT" "non_promotion_ceiling"
      s!"the method {r.method} does not support {c.toWire}"
    match r.outcome with
    | .success =>
      req (r.witnesses.length == classSize && (r.witnesses.map (·.1)).eraseDups.length == classSize)
        "F-MUF-WITNESS-AS-UNIVERSAL" "witnesses" "a success carries one witness per competitor of the class"
    | .counterexample =>
      req (r.obstruction.any (!·.isEmpty)) "F-MUF-OUTCOME-MERGED" "obstruction" "a counterexample carries its obstruction"
    | .timeout =>
      req (r.covered.any fun (k, n) => n == classSize && k < n) "F-MUF-COVERAGE-UNREPORTED" "class_covered"
        "a timeout reports the fraction of the class covered"
    | _ => .ok ()

/-- An accepted result is not universal, is scoped to the class, has a ceiling its method supports, and a success
has as many witnesses as the class has competitors. -/
@[gaimua_req "GM-MUE-023" "GM-MUE-024"]
theorem checkResult_sound (k : String) (n : Nat) (r : Result) (h : checkResult k n r = .ok ()) :
    r.isUniversal = false ∧ r.scope = k ∧ (∃ c, r.ceiling = some c ∧ within (methodCeiling r.method) c = true) ∧
      (r.outcome = .success → r.witnesses.length = n) := by
  unfold checkResult at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  cases hc : r.ceiling with
  | none => simp [hc, refuse] at h
  | some c =>
    simp only [hc] at h
    obtain ⟨h3, h⟩ := req_bind_ok h
    refine ⟨by simpa using h1, by simpa using h2, ⟨c, rfl, h3⟩, fun ho => ?_⟩
    simp only [ho] at h
    have := req_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1

/-- A derived result's status is within the ceiling of every antecedent. -/
@[gaimua_req "GM-MUE-024"]
def derive (antecedents : List Status) (claimed : Status) : J Unit :=
  req (antecedents.all fun c => decide (claimed ≤ c)) "F-MUF-CEILING-DROPPED" "non_promotion_ceiling"
    "a derived result carries the ceiling of each antecedent"

@[gaimua_req "GM-MUE-024"]
theorem derive_sound (as : List Status) (s : Status) (h : derive as s = .ok ()) : ∀ c ∈ as, s ≤ c := by
  have := req_ok h
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp this c hc)

/-! ## A bounded search on a finite category (ring R1 decides each step) -/

open Limits in
/-- Search the competitor cones in their enumerated order, at most `bound` of them: a competitor without exactly one
mediating arrow is a counterexample; a covered class with a witness for each is a success; otherwise a timeout with
the fraction covered. -/
def searchLimit (C : Category.FinCat) (D : Diagram) (L : Nat) (π : List Nat) (bound : Nat) :
    Outcome × List ((Nat × List Nat) × Nat) × Option (Nat × List Nat) × Nat × Nat :=
  let cs := cones C D
  let examined := cs.take bound
  match examined.find? (fun (X, ls) => (solutions C L π X ls).length != 1) with
  | some c => (.counterexample, [], some c, examined.length, cs.length)
  | none =>
    let ws := examined.filterMap fun (X, ls) => (solutions C L π X ls).head?.map ((X, ls), ·)
    if bound ≥ cs.length then (.success, ws, none, cs.length, cs.length)
    else (.timeout, ws, none, examined.length, cs.length)

open Limits in
/-- The outcomes of the search: a counterexample is a competitor cone without exactly one mediating arrow; a success
has covered every competitor cone. -/
@[gaimua_req "GM-MUE-025"]
theorem searchLimit_outcomes (C : Category.FinCat) (D : Diagram) (L : Nat) (π : List Nat) (b : Nat) :
    (∀ c ws k n, searchLimit C D L π b = (.counterexample, ws, some c, k, n) →
      c ∈ cones C D ∧ (solutions C L π c.1 c.2).length ≠ 1) ∧
    (∀ ws o k n, searchLimit C D L π b = (.success, ws, o, k, n) → b ≥ (cones C D).length) := by
  unfold searchLimit
  constructor
  · intro c ws k n h
    dsimp only at h
    split at h
    · rename_i c' hf
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨-, -, rfl, -, -⟩ := h
      exact ⟨List.mem_of_mem_take (List.mem_of_find?_eq_some hf), by simpa using List.find?_some hf⟩
    · split at h <;> simp at h
  · intro ws o k n h
    dsimp only at h
    split at h
    · simp at h
    · split at h
      · assumption
      · simp at h

/-! ## §41.5 The facade -/

/-- What a facade statement infers from an exact idempotent check. -/
def overreach : List String :=
  ["categorical-splitting", "geometric-image", "motive-membership", "correspondence-split", "no-projector"]

/-- A facade statement about an idempotent: its records, the kind of check, the matrix checked, and its inference. -/
structure Facade where
  proxy : String
  endomorphism : String
  equality : String
  check : String
  matrix : LinAlg.Mat
  dim : Nat
  inference : String
  deriving DecidableEq, Repr

@[gaimua_req "GM-MUE-036"]
def checkFacade (f : Facade) : J Unit := do
  req (!f.proxy.isEmpty && !f.endomorphism.isEmpty && !f.equality.isEmpty) "F-MUF-FACADE-OVERREACH" "records"
    "a facade statement resolves to its proxy, endomorphism, equality relation and exact check"
  req (f.check == "exact") "F-MUF-FACADE-OVERREACH" "check"
    s!"a {f.check} check is approximation evidence, not an exact idempotent"
  match Motive.checkIdempotent f.matrix f.dim with
  | .error (_, d) => refuse "F-MUF-FACADE-OVERREACH" "check" d
  | .ok () =>
    req (!overreach.contains f.inference) "F-MUF-FACADE-OVERREACH" "inference"
      s!"an exact idempotent check does not establish {f.inference}"

@[gaimua_req "GM-MUE-036"]
theorem checkFacade_sound (f : Facade) (h : checkFacade f = .ok ()) :
    f.check = "exact" ∧ Motive.mm f.matrix f.matrix = f.matrix ∧ overreach.contains f.inference = false := by
  unfold checkFacade at h
  obtain ⟨_, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  cases hi : Motive.checkIdempotent f.matrix f.dim with
  | error e => rw [hi] at h; obtain ⟨c, d⟩ := e; simp [refuse] at h
  | ok u =>
    rw [hi] at h
    exact ⟨by simpa using h2, Motive.idempotent_sound _ _ hi, by simpa using req_ok h⟩

/-! ## §41.6 Attempts and replay -/

/-- The seven disjoint terminal dispositions of an attempt (§41.6). -/
inductive Disposition where
  | success | multiplicity | boundedNonexistence | inconsistency | unknown | interruption | outOfScope
  deriving DecidableEq, Repr

def Disposition.all : List Disposition :=
  [.success, .multiplicity, .boundedNonexistence, .inconsistency, .unknown, .interruption, .outOfScope]

def Disposition.tag : Disposition → String
  | .success => "success" | .multiplicity => "multiplicity" | .boundedNonexistence => "bounded-nonexistence"
  | .inconsistency => "inconsistency" | .unknown => "unknown" | .interruption => "interruption"
  | .outOfScope => "out-of-scope"

structure Attempt where
  id : String
  request : String
  proxyVersion : String
  disposition : Disposition
  witnessScope : String
  claimedScope : String
  proposer : String
  solver : String
  certifier : String
  deriving DecidableEq, Repr

/-- The ledger of attempts and, beside them, the replays that diverged. -/
structure Ledger where
  attempts : List Attempt
  divergences : List (String × Disposition)
  deriving DecidableEq, Repr

@[gaimua_req "GM-MUE-037"]
def record (l : Ledger) (a : Attempt) : J Ledger := do
  req (!l.attempts.any (·.id == a.id)) "F-MUF-ATTEMPT-REWRITTEN" "attempt_id" s!"{a.id} is recorded; an attempt is immutable"
  req (a.certifier != a.solver && a.certifier != a.proposer && !a.certifier.isEmpty && independent a.certifier)
    "F-MUF-ATTEMPT-REWRITTEN" "certifier" "the proposer and solver cannot self-certify"
  req (a.claimedScope == a.witnessScope) "F-MUF-ATTEMPT-REWRITTEN" "scope"
    "a successful finite witness is not inflated beyond its declared finite scope"
  .ok { l with attempts := l.attempts ++ [a] }

/-- A recorded attempt's disposition is never rewritten; in particular an interruption is not bounded nonexistence. -/
@[gaimua_req "GM-MUE-037"]
def rewrite (old new : Disposition) : J Unit :=
  req (old == new) "F-MUF-ATTEMPT-REWRITTEN" "disposition"
    s!"{old.tag} is not rewritten as {new.tag}"

/-- A replay that agrees confirms the attempt; one that diverges is recorded beside it. -/
@[gaimua_req "GM-MUE-037"]
def replay (l : Ledger) (id : String) (d : Disposition) : J (Ledger × Bool) :=
  match l.attempts.find? (·.id == id) with
  | none => refuse "F-MUF-ATTEMPT-REWRITTEN" "attempt_id" s!"{id} is not a recorded attempt"
  | some a => if a.disposition == d then .ok (l, false) else .ok ({ l with divergences := l.divergences ++ [(id, d)] }, true)

/-- Recording appends, and replay never changes a recorded attempt. -/
@[gaimua_req "GM-MUE-037"]
theorem record_appends (l : Ledger) (a : Attempt) (l' : Ledger) (h : record l a = .ok l') :
    l'.attempts = l.attempts ++ [a] ∧ l.attempts.all (·.id != a.id) := by
  unfold record at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨_, h⟩ := req_bind_ok h
  obtain ⟨_, h⟩ := req_bind_ok h
  cases h
  refine ⟨rfl, ?_⟩
  simpa using h1

@[gaimua_req "GM-MUE-037"]
theorem replay_preserves (l : Ledger) (id : String) (d : Disposition) (r : Ledger × Bool) (h : replay l id d = .ok r) :
    r.1.attempts = l.attempts := by
  unfold replay at h
  split at h
  · simp [refuse] at h
  · split at h <;> (cases h; rfl)

end GaiMua.Universe.Factorization
