module

public import GaiMua.Core.Math.Finite

/-!
# Chapter 18 and Chapter 63: bounded proxies and the anabelian firewall

* **Plane labels** (`[GM-MTH-051]`, `[GM-ALG-092]`): every anabelian artifact carries a plane label — `A`
  (theorem-scoped), `B` (the GCA anabelian theater), `C` (literal inter-universal Teichmüller theory). A derived
  artifact inherits the most restrictive label of its antecedents (`propagate_dominates`); an artifact labelled
  `B` or `C` is refused at promotion; a derivation that drops the label is refused.
* **Almost zero with an explicit ideal** (`[GM-MTH-044]`, `[GM-ALG-081]`): in the executable model the ring is a
  finite product of prime fields `𝔽_p^k` and the ideal is given explicitly by an idempotent `e ∈ {0,1}^k`, so
  `m = eR` and `m² = m`. A module is a list of component multiplicities; it is almost zero exactly when `m M = 0`,
  that is when it vanishes on the components where `e` is one. An implicit ideal is `unsupported`, and an almost
  zero module that is not zero is reported as such, never as zero.
* **Validation reports** (`[GM-MTH-045]`, `[GM-MTH-048]`, `[GM-ALG-082]`, `[GM-ALG-084]`): each condition is
  verified, assumed or unverifiable, in separate fields; the conclusion scope is the verified set; a report that
  states an assumed condition as established is refused; a prism validation names the ring, the ideal, the
  Frobenius lift and the Nygaard data, each omission refused, and the presence of a field is never an axiom.
* **Valuation envelopes** (`[GM-MTH-047]`): the two frozen profiles are kept apart; an implicit conversion is
  refused.
-/

@[expose] public section

namespace GaiMua.Proxy

open Finite

/-! ## Plane labels -/

def rank : String → Option Nat
  | "A" => some 0 | "B" => some 1 | "C" => some 2 | _ => none

def ofRank : Nat → String
  | 0 => "A" | 1 => "B" | _ => "C"

/-- The label a derivation inherits: the most restrictive label among its antecedents. -/
def propagate (labels : List String) : Option String :=
  (labels.mapM rank).map fun rs => ofRank (rs.foldl max 0)

/-- The inherited label is at least as restrictive as every antecedent's: the inherited rank, the maximum of the
antecedents' ranks, dominates each of them. -/
@[gaimua_req "GM-MTH-051" "GM-ALG-092"]
theorem propagate_dominates (rs : List Nat) : ∀ r ∈ rs, r ≤ rs.foldl max 0 := by
  intro r hr
  have : ∀ (l : List Nat) (a : Nat), ∀ x ∈ l, x ≤ l.foldl max a := by
    intro l
    induction l with
    | nil => intro a x hx; cases hx
    | cons y l ih =>
      intro a x hx
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hmono : ∀ (l : List Nat) (b : Nat), b ≤ l.foldl max b := by
          intro l; induction l with
          | nil => intro b; exact Nat.le_refl _
          | cons z l ih' => intro b; exact Nat.le_trans (Nat.le_max_left b z) (ih' _)
        exact Nat.le_trans (Nat.le_max_right a x) (hmono l _)
      · exact ih _ x hx'
  exact this rs 0 r hr

/-- `[GM-MTH-051]`: a derived artifact's declared label must be the propagated one; promotion only from plane `A`. -/
@[gaimua_req "GM-MTH-051" "GM-ALG-092"]
def judgeArtifact (antecedents : List String) (declared : Option String) (promote : Bool) : R String := do
  let d ← match declared with
    | some d => pure d
    | none => throw ("F-PRX-PLANE-UNLABELLED", "an anabelian artifact carries its plane label")
  let inherited ← match propagate antecedents with
    | some l => pure l
    | none => throw ("F-PRX-PLANE-UNLABELLED", "an antecedent carries no plane label")
  let need' := if antecedents.isEmpty then d else inherited
  need (rank d == rank need' || (rank d).getD 0 > (rank need').getD 0) "F-PRX-TAINT-DROPPED"
    s!"the derivation carries plane {d}, below the inherited plane {need'}"
  need (!promote || d == "A") "F-PRX-TAINTED-PROMOTION" s!"an artifact labelled {d} does not reach a promotion path"
  pure d

/-! ## Almost zero, with an explicit ideal -/

/-- `[GM-MTH-044]`: `M` (multiplicities per component) is almost zero for the ideal `eR` (`e` a 0/1 vector). -/
@[gaimua_req "GM-MTH-044" "GM-ALG-081"]
def almostZero (e : Option (List Nat)) (M : List Nat) : R String := do
  let e ← match e with
    | some e => pure e
    | none => throw ("F-PRX-IDEAL-IMPLICIT", "unsupported: the ideal is not explicitly presented")
  need (e.length == M.length && e.all (· ≤ 1)) "F-PRX-IDEAL-IMPLICIT"
    "unsupported: the ideal is presented by an idempotent of F_p^k with one entry per component"
  let az := (e.zip M).all fun (ei, mi) => ei == 0 || mi == 0
  pure (if !az then "NotAlmostZero" else if M.all (· == 0) then "Zero" else "AlmostZeroNotZero")

/-! ## Validation reports -/

def statuses : List String := ["verified", "assumed", "unverifiable"]

/-- `[GM-MTH-045]`: a condition-by-condition report; the conclusion scope is the verified set. -/
@[gaimua_req "GM-MTH-045" "GM-ALG-082"]
def validationReport (conditions : List (String × String)) (claimedEstablished : List String) : R (List String) := do
  need (conditions.all fun (_, s) => statuses.contains s) "F-PRX-ASSUMED-AS-VERIFIED"
    "each condition is verified, assumed or unverifiable"
  let verified := (conditions.filter (·.2 == "verified")).map (·.1)
  match claimedEstablished.find? (!verified.contains ·) with
  | some c => throw ("F-PRX-ASSUMED-AS-VERIFIED", s!"{c} is reported as established without having been verified")
  | none => pure verified

/-- `[GM-MTH-048]`, `[GM-ALG-084]`: a prism validation names its four data; every axiom stays an obligation unless a
checked certificate is supplied for it. -/
@[gaimua_req "GM-MTH-048" "GM-ALG-084"]
def prismValidation (present : List String) (certified : List String) : R (List (String × String)) := do
  match ["ring", "ideal", "frobenius_lift", "nygaard_data"].find? (!present.contains ·) with
  | some f => throw ("F-HAP-FIELDS-AS-AXIOMS", s!"the prism validation requires {f} explicitly")
  | none => pure ()
  pure (["delta-structure", "ideal-defines-cartier-divisor", "p-in-ideal-plus-frobenius-image", "nygaard-filtration"].map
    fun a => (a, if certified.contains a then "verified by certificate" else "open"))

/-- `[GM-MTH-047]`: a valuation envelope is used only under its declared profile; conversion is explicit. -/
@[gaimua_req "GM-MTH-047"]
def useEnvelope (declared expected : String) (explicitConversion : Bool) : R Unit :=
  need (declared == expected || explicitConversion) "F-PRX-ENVELOPE-IMPLICIT-CONVERSION"
    s!"a {declared} is not used where a {expected} is expected without a declared conversion"

end GaiMua.Proxy
