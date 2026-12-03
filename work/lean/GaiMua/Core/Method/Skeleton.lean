module

public import GaiMua.Req

/-!
# The method calculus: roles and proof skeletons (E1; specification extension `MCL`)

A **role** is an interface together with a certificate requirement ("an auxiliary object, with a certificate of its
order of vanishing"). A **skeleton** is a list of roles, the constraints between them and a conclusion. An
**instance** gives, for every role, a stand-in and its certificate. The **soundness metatheorem** of a skeleton
says: for every instance, if every role's certificate holds, the conclusion holds. A skeleton is therefore a proved
method, not a heuristic, and discovery with it becomes the search, in a target world, for a certified stand-in of
every role.

* `SkeletonDecl` is the skeleton as data: family, roles, constraints, conclusion, the name of its soundness theorem
  (or none while the skeleton is only stated) and its historical instances. A family enters the library only with
  three historical instances from three different fields (`historyOk`, `[GM-MCL-003]`), so that the method is
  general by construction and not fitted to one problem.
* `Skeleton Inst` is the skeleton as mathematics: one certificate proposition per role, in the order of the
  declaration (`certs_length`), the conclusion, and the field `sound`, the soundness metatheorem itself. A value of
  this type cannot be built without the proof (`[GM-MCL-001]`).
* `Skeleton.apply` is the only way to obtain a conclusion from a skeleton: every certificate, then the conclusion
  (`[GM-MCL-002]`). A forged certificate is a term that does not have the certificate's type; the kernel refuses
  it, and no conclusion is produced.
* `Skeleton.Necessary` is the negative control of a role: an instance in which every other certificate holds and the
  conclusion fails. A role with such a witness cannot be dropped; the four proved families carry one for every role
  (`[GM-MCL-007]`).

This module imports no Mathlib (it belongs to the kernel service's closure); the families live in
`GaiMua.Core.Method.Families`, which use Mathlib and are audited with the library.
-/

@[expose] public section

universe u

namespace GaiMua.Method

/-- How a role's certificate may be supplied. -/
inductive CertKind where
  /-- a Lean term the kernel checks against the role's requirement -/
  | proof
  /-- a finite certificate that a checker of ring R1 re-runs (computation as certificate) -/
  | certificate
  /-- an external theorem entering with its source locator and status (E10); the conclusion stays conditional -/
  | literature
  deriving DecidableEq, Repr

def CertKind.tag : CertKind → String
  | .proof => "proof"
  | .certificate => "certificate"
  | .literature => "literature"

def CertKind.ofTag? : String → Option CertKind
  | "proof" => some .proof
  | "certificate" => some .certificate
  | "literature" => some .literature
  | _ => none

theorem CertKind.ofTag_tag (k : CertKind) : CertKind.ofTag? k.tag = some k := by cases k <;> rfl

/-- A role: its name, the interface a stand-in must have, the requirement its certificate must establish, and the
certificate kinds it admits. -/
structure Role where
  name : String
  interface : String
  requirement : String
  kinds : List CertKind
  deriving Repr

/-- A historical instance of a skeleton family: the work, its field, and what each role was in it. -/
structure HistoricalInstance where
  work : String
  field : String
  source : String
  stands : List (String × String)
  deriving Repr

/-- The declaration of a skeleton: everything about it that is data. -/
structure SkeletonDecl where
  id : String
  family : String
  roles : List Role
  constraints : List String
  conclusion : String
  /-- the Lean name of the soundness metatheorem; `none` while the skeleton is only stated -/
  soundTheorem : Option String
  history : List HistoricalInstance
  deriving Repr

def SkeletonDecl.roleNames (d : SkeletonDecl) : List String := d.roles.map (·.name)

/-- Three historical instances from three different fields (`[GM-MCL-003]`). -/
def SkeletonDecl.historyOk (d : SkeletonDecl) : Bool :=
  (d.history.map (·.field)).eraseDups.length ≥ 3 && d.history.all fun h => !h.source.isEmpty

/-- A declaration is well formed when its roles are nonempty with distinct names, each role admits a certificate
kind, each historical instance names what every role was, and the history passes `historyOk`. -/
def SkeletonDecl.wellFormed (d : SkeletonDecl) : Bool :=
  !d.roles.isEmpty && d.roleNames.eraseDups.length == d.roles.length && d.roles.all (!·.kinds.isEmpty) &&
    d.history.all (fun h => d.roleNames.all fun r => (h.stands.lookup r).isSome) && d.historyOk

theorem SkeletonDecl.historyOk_of_wellFormed (d : SkeletonDecl) (h : d.wellFormed = true) : d.historyOk = true := by
  simp only [wellFormed, Bool.and_eq_true] at h
  exact h.2

/-- A proved method: one certificate per role, the conclusion, and the soundness metatheorem. -/
structure Skeleton (Inst : Type u) where
  decl : SkeletonDecl
  certs : Inst → List Prop
  certs_length : ∀ i, (certs i).length = decl.roles.length
  concl : Inst → Prop
  sound : ∀ i, (∀ p ∈ certs i, p) → concl i

namespace Skeleton

variable {Inst : Type u}

/-- The certificate proposition of role number `r` of an instance. -/
def cert (S : Skeleton Inst) (i : Inst) (r : Fin S.decl.roles.length) : Prop :=
  (S.certs i)[r.val]'(by rw [S.certs_length]; exact r.isLt)

/-- All certificates of an instance hold. -/
def Certified (S : Skeleton Inst) (i : Inst) : Prop := ∀ p ∈ S.certs i, p

/-- **Applying a proved method.** Every role certified, the conclusion holds (`[GM-MCL-001]`, `[GM-MCL-002]`). -/
@[gaimua_req "GM-MCL-001" "GM-MCL-002"]
theorem apply (S : Skeleton Inst) (i : Inst) (h : S.Certified i) : S.concl i := S.sound i h

/-- Certified, read role by role. -/
theorem certified_iff (S : Skeleton Inst) (i : Inst) :
    S.Certified i ↔ ∀ r : Fin S.decl.roles.length, S.cert i r := by
  constructor
  · intro h r
    exact h _ (List.getElem_mem _)
  · intro h p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    exact h ⟨k, by rw [← S.certs_length i]; exact hk⟩

/-- The negative control of role `r`: an instance where every other role is certified and the conclusion fails.
Its existence shows that the role cannot be dropped from the method (`[GM-MCL-007]`). -/
def Necessary (S : Skeleton Inst) (r : Fin S.decl.roles.length) : Prop :=
  ∃ i, (∀ r' : Fin S.decl.roles.length, r' ≠ r → S.cert i r') ∧ ¬ S.concl i

/-- A necessary role is never certified in its own negative control: the soundness theorem forbids it. -/
@[gaimua_req "GM-MCL-007"]
theorem Necessary.not_cert (S : Skeleton Inst) (r : Fin S.decl.roles.length) :
    ∀ i, (∀ r' : Fin S.decl.roles.length, r' ≠ r → S.cert i r') → ¬ S.concl i → ¬ S.cert i r := by
  intro i hothers hfail hr
  apply hfail
  refine S.apply i ((S.certified_iff i).2 fun r' => ?_)
  by_cases e : r' = r
  · exact e ▸ hr
  · exact hothers r' e

end Skeleton

theorem certified2 {a b : Prop} : (∀ p ∈ [a, b], p) ↔ a ∧ b := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
theorem certified3 {a b c : Prop} : (∀ p ∈ [a, b, c], p) ↔ a ∧ b ∧ c := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
theorem certified4 {a b c d : Prop} : (∀ p ∈ [a, b, c, d], p) ↔ a ∧ b ∧ c ∧ d := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]

/-- Every role of a skeleton is necessary. -/
def AllNecessary {Inst : Type u} (S : Skeleton Inst) : Prop := ∀ r, S.Necessary r

/-- Build the role index from a number, for the negative controls of the families. -/
def Skeleton.role {Inst : Type u} (S : Skeleton Inst) (k : Nat) (h : k < S.decl.roles.length := by decide) :
    Fin S.decl.roles.length := ⟨k, h⟩

end GaiMua.Method
