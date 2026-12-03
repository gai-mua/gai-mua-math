module

public import GaiMua.Core.Universe.Boundary

/-!
# Chapter 42: realisation prisms and non-equivalence

* **Pairs** (`[GM-MUE-026]`). A prism over `n` realisations records every pair, compared or not (with a reason when
  not); a silently uncompared pair is refused (`checkPrism_sound`).
* **Comparison** (`[GM-MUE-027]`, `[GM-MUE-028]`). The comparison of two realisations on an invariant over a range is
  computed exactly: agreement over the range, or a non-equivalence whose witness is the first differing coefficient
  with both values (`compare_agreement`, `compare_witness`). An agreement carries its range and is never recorded at
  `Equality` or `Isomorphism`; a disagreement is recorded, never averaged, and never decided for one side without an
  independent argument.
* **Non-equivalence** (`[GM-MUE-029]`, `[GM-MUE-039]`). A non-equivalence states that it does not establish either
  realisation incorrect, and no claim about the approximated object is drawn from it. A witnessed non-equivalence
  binds the relation refuted, its world, class and scope, a separating observable, the preservation implication,
  the failing observations and the evidence for each step, and names the level refuted; without the implication the
  record is a signature mismatch or an alignment residual, located (`classify_sound`).
* **Links** (`[GM-MUE-030]`). A link carries its strength from the ladder, and a use is admitted only to the extent
  the strength supports (`use_sound`).
* **Failures** (`[GM-MUE-040]`). A failure is recorded in one of the eight families with its scope; a generic failed
  state, and an absent witness recorded as a witness of absence, are refused.
-/

@[expose] public section

namespace GaiMua.Universe.Prism

open Check Identity Universe

/-! ## §42.4 The ladder -/

inductive Strength where
  | equality | isomorphism | comparable | nonIdentifying
  deriving DecidableEq, Repr

def Strength.tag : Strength → String
  | .equality => "Equality" | .isomorphism => "Isomorphism" | .comparable => "Comparable"
  | .nonIdentifying => "NonIdentifying"

def Strength.ofTag? (s : String) : Option Strength :=
  [Strength.equality, .isomorphism, .comparable, .nonIdentifying].find? (·.tag == s)

/-- What a use of a link asks for. -/
inductive Use where
  | substitute
  | transport (witness : String)
  | compare (invariant : String)
  | juxtapose
  deriving DecidableEq, Repr

/-- `Equality` supports substitution in any context; `Isomorphism` transport along the given isomorphism with its
witness; `Comparable` the comparison of the named invariants only; `NonIdentifying` juxtaposition only. -/
def supports (s : Strength) (named : List String) : Use → Bool
  | .substitute => s == .equality
  | .transport w => (s == .equality || s == .isomorphism) && !w.isEmpty
  | .compare i => s == .equality || s == .isomorphism || (s == .comparable && named.contains i)
  | .juxtapose => true

@[gaimua_req "GM-MUE-030"]
def use (s : Strength) (named : List String) (u : Use) : J Unit :=
  req (supports s named u) "F-PRS-LINK-OVERDRIVEN" "strength" s!"a {s.tag} link does not support this use"

@[gaimua_req "GM-MUE-030"]
theorem use_sound (s : Strength) (n : List String) (u : Use) (h : use s n u = .ok ()) :
    (u = .substitute → s = .equality) ∧ (∀ i, u = .compare i → s = .comparable → i ∈ n) ∧
      (s = .nonIdentifying → u = .juxtapose) := by
  have := req_ok h
  refine ⟨fun hu => ?_, fun i hu hs => ?_, fun hs => ?_⟩
  · subst hu; simpa [supports] using this
  · subst hu hs; simpa [supports] using this
  · subst hs; cases u <;> simp_all [supports]

/-! ## §42.1–§42.3 Comparison records and the prism -/

inductive Outcome where
  | agreement | nonEquivalence | indeterminate
  deriving DecidableEq, Repr

/-- `ComparisonRecord` (§42.6), as received. -/
structure Record where
  left : String
  right : String
  performed : Bool
  reason : String
  invariants : List String
  range : Option String
  outcome : Outcome
  strength : Strength
  witness : Option String
  deriving DecidableEq, Repr

def Record.covers (r : Record) (a b : String) : Bool := (r.left == a && r.right == b) || (r.left == b && r.right == a)

def pairs : List String → List (String × String)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ pairs xs

@[gaimua_req "GM-MUE-026" "GM-MUE-027" "GM-MUE-028"]
def checkRecord (r : Record) : J Unit := do
  req (r.performed || !r.reason.isEmpty) "F-PRS-PAIR-UNRECORDED" "performed" "a comparison not performed names its reason"
  if r.performed then
    match r.outcome with
    | .agreement => do
      req (r.range.any (!·.isEmpty) && !r.invariants.isEmpty) "F-PRS-RANGE-ABSENT" "range"
        "an agreement carries the invariants compared and the range over which each was computed"
      req (r.strength != .equality && r.strength != .isomorphism) "F-PRS-AGREEMENT-AS-IDENTITY" "strength"
        "agreement over a range is not an identity or an isomorphism"
    | .nonEquivalence =>
      req (r.witness.any (!·.isEmpty) && !r.invariants.isEmpty) "F-PRS-WITNESS-ABSENT" "witness"
        "a non-equivalence carries its witness and the invariant on which the realisations differ"
    | .indeterminate => .ok ()

/-- A prism over the realisations records every pair once, each record passing `checkRecord`. -/
@[gaimua_req "GM-MUE-026"]
def checkPrism (realisations : List String) (rs : List Record) : J Unit := do
  (pairs realisations).forM fun (a, b) =>
    req ((rs.filter (·.covers a b)).length == 1) "F-PRS-PAIR-UNRECORDED" "pair" s!"the pair ({a}, {b}) is not recorded once"
  rs.forM checkRecord

/-- Every pair of an accepted prism has exactly one record, and every record passed its check. -/
@[gaimua_req "GM-MUE-026"]
theorem checkPrism_sound (rl : List String) (rs : List Record) (h : checkPrism rl rs = .ok ()) :
    (∀ p ∈ pairs rl, (rs.filter (·.covers p.1 p.2)).length = 1) ∧ ∀ r ∈ rs, checkRecord r = .ok () := by
  unfold checkPrism at h
  cases h1 : (pairs rl).forM (fun (x : String × String) =>
      req ((rs.filter (·.covers x.1 x.2)).length == 1) "F-PRS-PAIR-UNRECORDED" "pair"
        s!"the pair ({x.1}, {x.2}) is not recorded once") with
  | error e => rw [h1] at h; cases h
  | ok u =>
    rw [h1] at h
    simp only [bind, Except.bind] at h
    refine ⟨fun p hp => ?_, fun r hr => forM_ok rs checkRecord h r hr⟩
    have := forM_ok _ _ (by cases u; exact h1) p hp
    simpa using req_ok this

/-! ## The exact comparison of two realisations on an invariant -/

/-- The result of comparing the coefficients of an invariant over the first `k`. -/
inductive Comparison where
  | agreement (k : Nat)
  | differs (index : Nat) (left right : Rat)
  deriving DecidableEq, Repr

def firstDiff : Nat → List Rat → List Rat → Option (Nat × Rat × Rat)
  | _, [], [] => none
  | i, a :: as, b :: bs => if a == b then firstDiff (i + 1) as bs else some (i, a, b)
  | i, a :: _, [] => some (i, a, 0)
  | i, [], b :: _ => some (i, 0, b)

/-- Compare two realisations' values of an invariant over the range `k` (the first `k` coefficients). -/
@[gaimua_req "GM-MUE-028"]
def compare (k : Nat) (a b : List Rat) : Comparison :=
  match firstDiff 0 (a.take k) (b.take k) with
  | none => .agreement k
  | some (i, x, y) => .differs i x y

theorem firstDiff_none (i : Nat) : ∀ (a b : List Rat), firstDiff i a b = none → a = b
  | [], [], _ => rfl
  | x :: as, y :: bs, h => by
    unfold firstDiff at h
    split at h
    · rename_i he; rw [beq_iff_eq.mp he, firstDiff_none (i + 1) as bs h]
    · cases h
  | _ :: _, [], h => by simp [firstDiff] at h
  | [], _ :: _, h => by simp [firstDiff] at h

theorem firstDiff_some (i : Nat) : ∀ (a b : List Rat) (j : Nat) (x y : Rat), firstDiff i a b = some (j, x, y) →
    x ≠ y ∨ a.length ≠ b.length
  | [], [], _, _, _, h => by simp [firstDiff] at h
  | x' :: as, y' :: bs, j, x, y, h => by
    unfold firstDiff at h
    split at h
    · rcases firstDiff_some (i + 1) as bs j x y h with h' | h'
      · exact .inl h'
      · exact .inr (by simpa using h')
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact .inl (by simpa using ‹¬(x' == y') = true›)
  | _ :: _, [], _, _, _, _ => .inr (by simp)
  | [], _ :: _, _, _, _, _ => .inr (by simp)

/-- An agreement means the two coincide on the first `k` coefficients. -/
@[gaimua_req "GM-MUE-027" "GM-MUE-028"]
theorem compare_agreement (k : Nat) (a b : List Rat) (h : compare k a b = .agreement k) : a.take k = b.take k := by
  unfold compare at h
  split at h
  · exact firstDiff_none 0 _ _ ‹_›
  · cases h

/-- A difference is witnessed: two different values at one index, or a length mismatch within the range. -/
@[gaimua_req "GM-MUE-028"]
theorem compare_witness (k : Nat) (a b : List Rat) (i : Nat) (x y : Rat) (h : compare k a b = .differs i x y) :
    x ≠ y ∨ (a.take k).length ≠ (b.take k).length := by
  unfold compare at h
  split at h
  · cases h
  · rename_i i' x' y' hf
    cases h
    exact firstDiff_some 0 _ _ _ _ _ hf

/-- How a disagreement is handled: recorded; averaging is refused; preferring one side needs an independent argument,
which then, and not the prism, carries the preference. -/
@[gaimua_req "GM-MUE-028"]
def resolve (how : String) (independentArgument : String) : J Unit :=
  if how == "record" then .ok ()
  else if how == "average" || how == "reconcile" then
    refuse "F-PRS-DISAGREEMENT-AVERAGED" "resolution" "disagreeing values are recorded, never averaged or reconciled"
  else req (how == "select" && !independentArgument.isEmpty) "F-PRS-DISAGREEMENT-SELECTED" "resolution"
    "one side of a disagreement is not preferred without an independent argument"

/-- An agreement licenses no substitution (`[GM-MUE-027]`): the link it yields is `Comparable` on its invariants. -/
@[gaimua_req "GM-MUE-027"]
def substituteOnAgreement (r : Record) : J Unit :=
  req (r.outcome != .agreement) "F-PRS-SUBSTITUTION" "substitution"
    "agreement over a range is not a licence to substitute one realisation for another"

/-! ## §42.3 Non-equivalence -/

/-- A non-equivalence record, as received. -/
structure NonEquivalence where
  relation : String
  level : Option Strength
  world : String
  objectClass : String
  scope : String
  observable : String
  preservation : Option String
  failing : List String
  stepEvidence : List String
  doesNotEstablish : List String
  location : String
  deriving DecidableEq, Repr

/-- What the record is: a witnessed non-equivalence, or a located signature mismatch or alignment residual. -/
inductive Kind where
  | witnessed (level : Strength)
  | mismatch (location : String)
  deriving DecidableEq, Repr

/-- A witnessed non-equivalence has all its bindings; without the preservation implication, a record claimed as a
non-equivalence is refused, and the same record is a signature mismatch located where it fails. -/
@[gaimua_req "GM-MUE-039"]
def classify (n : NonEquivalence) (claimedNonEquivalence : Bool) : J Kind :=
  match n.preservation, n.level with
  | some p, some l =>
    if !p.isEmpty && !n.relation.isEmpty && !n.world.isEmpty && !n.objectClass.isEmpty && !n.scope.isEmpty &&
        !n.observable.isEmpty && !n.failing.isEmpty && !n.stepEvidence.isEmpty then .ok (.witnessed l)
    else refuse "F-PRS-NONEQUIVALENCE-UNWITNESSED" "bindings"
      "a witnessed non-equivalence binds relation, world, class, scope, observable, preservation, observations and evidence"
  | _, _ =>
    if claimedNonEquivalence then refuse "F-PRS-NONEQUIVALENCE-UNWITNESSED" "preservation"
      "without the preservation implication and the level refuted, this is a signature mismatch or an alignment residual"
    else if n.location.isEmpty then refuse "F-PRS-NONEQUIVALENCE-UNWITNESSED" "location"
      "a mismatch is located where it fails"
    else .ok (.mismatch n.location)

@[gaimua_req "GM-MUE-039"]
theorem classify_sound (n : NonEquivalence) (c : Bool) (l : Strength) (h : classify n c = .ok (.witnessed l)) :
    (∃ p, n.preservation = some p ∧ p ≠ "") ∧ n.level = some l ∧ n.observable ≠ "" ∧ n.failing ≠ [] := by
  unfold classify at h
  split at h
  · rename_i p l' hp hl
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, String.isEmpty_eq_false_iff,
        List.isEmpty_eq_false_iff] at hc
      exact ⟨⟨p, hp, by simpa using hc.1.1.1.1.1.1.1⟩, hl, by simpa using hc.1.1.2, hc.1.2⟩
    · simp [refuse] at h
  · split at h
    · simp [refuse] at h
    · split at h
      · simp [refuse] at h
      · cases h

/-- A non-equivalence states that it establishes neither realisation incorrect. -/
@[gaimua_req "GM-MUE-029"]
def checkStatement (n : NonEquivalence) : J Unit :=
  req (n.doesNotEstablish.contains "either-realisation-incorrect") "F-PRS-OBJECT-CLAIM" "does_not_establish"
    "a non-equivalence does not establish either realisation to be incorrect"

/-- No claim about the approximated object is derived from a non-equivalence. -/
@[gaimua_req "GM-MUE-029"]
def deriveClaim (subject : String) : J Unit :=
  req (subject == "diagram") "F-PRS-OBJECT-CLAIM" "subject"
    s!"a non-equivalence is a statement about the diagram, not about {subject}"

/-! ## §42.5 Failure families -/

def families : List String :=
  ["input-and-world", "diagram", "realisation", "comparison", "factorization", "facade", "evidence", "operational"]

@[gaimua_req "GM-MUE-040"]
def recordFailure (family scope : String) : J Unit := do
  req (families.contains family) "F-PRS-FAILURE-GENERIC" "family" s!"{family} is not one of the eight families of MUE"
  req (!scope.isEmpty) "F-PRS-FAILURE-GENERIC" "scope" "a failure is recorded with its scope"

/-- Absence of a witness is not a witness of absence: nonexistence is recorded only on a proof receipt, so an empty
candidate list, a timeout, an unknown answer or an exhausted bound is never recorded as nonexistence. -/
@[gaimua_req "GM-MUE-040"]
def recordNonexistence (evidence : String) : J Unit :=
  req (evidence.startsWith "proof:" && evidence.length > 6)
    "F-PRS-FAILURE-GENERIC" "evidence" "absence of a witness is not a witness of absence"

@[gaimua_req "GM-MUE-040"]
theorem recordFailure_sound (f s : String) (h : recordFailure f s = .ok ()) : f ∈ families ∧ s ≠ "" := by
  unfold recordFailure at h
  obtain ⟨h1, h2⟩ := req_bind_ok h
  exact ⟨List.contains_iff_mem.mp h1, by simpa using req_ok h2⟩

namespace Example

/-- §42.8, second row: two characteristic polynomials of Frobenius differing in one coefficient. The values are the
fixture's, not data of any curve. -/
def pointCount : List Rat := [1, 2, 4, 8, 16]
def supplied : List Rat := [1, 2, 5, 8, 16]

@[gaimua_req "GM-MUE-028"]
theorem example_differs : compare 5 pointCount supplied = .differs 2 4 5 := by decide

@[gaimua_req "GM-MUE-027"]
theorem example_agrees_below : compare 2 pointCount supplied = .agreement 2 := by decide

end Example

end GaiMua.Universe.Prism
