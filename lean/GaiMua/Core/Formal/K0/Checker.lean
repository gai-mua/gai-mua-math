module

public import GaiMua.Core.Formal.K0.Meta

/-!
# AURORA-K0: the algorithmic checker and its correspondence with the rules (K0-META-006, -007)

`infer` is the syntax-directed checker of [S01, Vol. III, §70.17] (`CHECK_BY_SYNTAX`): it synthesises the type of a
term in a context, consulting the context for declarations and receipts and nothing else (no implicit arguments, no
ambient registry). `sortCheck` and `ctxCheck` decide sort formation and context well-formedness.

* **K0-META-006** (`infer_sound`, `infer_complete`, `sortCheck_sound`, `sortCheck_complete`, `ctxCheck_iff`): in a
  well-formed context the checker returns `A` exactly when the rules derive `t : A`; it decides sort formation and
  context formation exactly.
* **K0-META-007** (`defEqB_iff`): definitional equality of the declared fragment is decided by `defEqB`.
-/

@[expose] public section

namespace GaiMua.K0

open Expr

variable (E : Edition)

def lookupDecl (Γ : Ctx) (x : String) : Option Expr :=
  Γ.findSome? fun | .decl y a => if y == x then some a else none | _ => none

def hasRcptFor (Γ : Ctx) (p : Expr) : Bool := Γ.any fun | .rcpt _ q => q == p | _ => false

def rcptOf (Γ : Ctx) (k : Ref) : Option Expr :=
  Γ.findSome? fun | .rcpt r p => if r == k then some p else none | _ => none

/-- `CHECK_BY_SYNTAX`: the type of a term, or nothing. -/
def infer (Γ : Ctx) : Expr → Option Expr
  | var x => lookupDecl Γ x
  | world i l => if i < E.maxLevel && hasRcptFor Γ (lawAdm i l) then some (worldS i) else none
  | species w p => match infer Γ w with
    | some (worldS _) => if hasRcptFor Γ (specPredAdm w p) then some (speciesS w) else none
    | _ => none
  | manif w s d r h => match infer Γ w, infer Γ s with
    | some (worldS _), some (speciesS w') =>
      if w' == w && E.histSubject h w s d && Γ.contains (.rcpt r (member d w s)) then some (manifS w s) else none
    | _, _ => none
  | transport x y r => match infer Γ x, infer Γ y with
    | some (manifS _ _), some (manifS _ _) => if Γ.contains (.rcpt r (transAdm x y)) then some (transS x y) else none
    | _, _ => none
  | histEmpty x => (infer Γ x).map fun _ => histS x
  | histExtend h e => match infer Γ h with
    | some (histS x) => if hasRcptFor Γ (eventAdm x e) then some (histS x) else none
    | _ => none
  | witness p r => if Γ.contains (.rcpt r p) then some (witnessS p) else none
  | refl a t => if infer Γ t == some a then some (idS a t t) else none
  | compression a k t u =>
    if infer Γ t == some a && infer Γ u == some a then
      match rcptOf Γ k with
      | some (compAuth a' t' u' r _ _ _) =>
        if a' == a && t' == t && u' == u && Γ.contains (.rcpt r (equivalent a t u)) then some (compEqS a k t u) else none
      | _ => none
    else none
  | _ => none

/-- Sort formation. -/
def sortCheck (Γ : Ctx) : Expr → Bool
  | univ i | worldS i => decide (i < E.maxLevel)
  | speciesS w => match infer E Γ w with | some (worldS _) => true | _ => false
  | manifS w s => (match infer E Γ w with | some (worldS _) => true | _ => false) && infer E Γ s == some (speciesS w)
  | transS x y => (match infer E Γ x with | some (manifS _ _) => true | _ => false) &&
      (match infer E Γ y with | some (manifS _ _) => true | _ => false)
  | histS x => (infer E Γ x).isSome
  | witnessS p => p.kind == .prop && p.vars.all Γ.declared.contains
  | idS a t u | compEqS a _ t u => sortCheck Γ a && infer E Γ t == some a && infer E Γ u == some a
  | _ => false

def entryOk (Γ : Ctx) : Entry → Bool
  | .decl x a => sortCheck E Γ a && !Γ.names.contains x
  | .rcpt r p => p.kind == .prop && p.vars.all Γ.declared.contains && E.bound r p && !Γ.names.contains r

/-- Context formation, over the reversed list (the last entry first). -/
def okRev : List Entry → Bool
  | [] => true
  | e :: rest => okRev rest && entryOk E rest.reverse e

def ctxCheck (Γ : Ctx) : Bool := okRev E Γ.reverse

/-- Definitional equality of the declared fragment, decided. -/
def defEqB (Γ : Ctx) (t u a : Expr) : Bool := ctxCheck E Γ && t == u && infer E Γ t == some a

variable {E}

/-! ## Lemmas on the lookups -/

theorem lookupDecl_sound {Γ : Ctx} {x : String} {a : Expr} (h : lookupDecl Γ x = some a) : Entry.decl x a ∈ Γ := by
  unfold lookupDecl at h
  induction Γ with
  | nil => simp at h
  | cons e l ih =>
    simp only [List.findSome?_cons] at h
    split at h
    · rename_i b hb
      cases h
      cases e with
      | decl y c =>
        simp only at hb
        split at hb
        · rename_i hy; cases hb; rw [beq_iff_eq.mp hy]; exact List.mem_cons_self
        · cases hb
      | rcpt _ _ => simp at hb
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookupDecl_complete {Γ : Ctx} (hc : CtxOk E Γ) {x : String} {a : Expr} (h : Entry.decl x a ∈ Γ) :
    lookupDecl Γ x = some a := by
  cases hl : lookupDecl Γ x with
  | some b => rw [lookup_unique hc h (lookupDecl_sound hl)]
  | none =>
    unfold lookupDecl at hl
    have := List.findSome?_eq_none_iff.mp hl _ h
    simp at this

theorem hasRcptFor_iff {Γ : Ctx} {p : Expr} : hasRcptFor Γ p = true ↔ ∃ r, Entry.rcpt r p ∈ Γ := by
  unfold hasRcptFor
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he, h⟩
    cases e with
    | rcpt r q => exact ⟨r, by rw [← beq_iff_eq.mp h]; exact he⟩
    | decl _ _ => simp at h
  · rintro ⟨r, hr⟩; exact ⟨_, hr, by simp⟩

theorem rcptOf_sound {Γ : Ctx} {k : Ref} {p : Expr} (h : rcptOf Γ k = some p) : Entry.rcpt k p ∈ Γ := by
  unfold rcptOf at h
  induction Γ with
  | nil => simp at h
  | cons e l ih =>
    simp only [List.findSome?_cons] at h
    split at h
    · rename_i b hb
      cases h
      cases e with
      | rcpt r q =>
        simp only at hb
        split at hb
        · rename_i hr; cases hb; rw [beq_iff_eq.mp hr]; exact List.mem_cons_self
        · cases hb
      | decl _ _ => simp at hb
    · exact List.mem_cons_of_mem _ (ih h)

theorem rcptOf_complete {Γ : Ctx} (hc : CtxOk E Γ) {k : Ref} {p : Expr} (h : Entry.rcpt k p ∈ Γ) :
    rcptOf Γ k = some p := by
  cases hl : rcptOf Γ k with
  | some q => rw [rcpt_unique hc h (rcptOf_sound hl)]
  | none =>
    unfold rcptOf at hl
    have := List.findSome?_eq_none_iff.mp hl _ h
    simp at this

/-! ## K0-META-006: soundness -/

/-- In a well-formed context, a type the checker returns is derivable. -/
@[gaimua_req "GM-FML-063"]
theorem infer_sound {Γ : Ctx} (hc : CtxOk E Γ) : ∀ (t a : Expr), infer E Γ t = some a → HasType E Γ t a := by
  intro t
  induction t with
  | var x => intro a h; exact .var hc (lookupDecl_sound h)
  | world i l =>
    intro a h
    simp only [infer] at h
    split at h
    · rename_i hb
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨r, hr⟩ := hasRcptFor_iff.mp hb.2
      exact .world hc hb.1 hr
    · cases h
  | species w p ihw =>
    intro a h
    simp only [infer] at h
    split at h
    · rename_i i hw
      split at h
      · rename_i hb; cases h; obtain ⟨r, hr⟩ := hasRcptFor_iff.mp hb; exact .species (ihw _ hw) hr
      · cases h
    · cases h
  | manif w s d r hh ihw ihs =>
    intro a h
    simp only [infer] at h
    split at h
    · rename_i i w' hw hs
      split at h
      · rename_i hb
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
        obtain ⟨⟨rfl, h2⟩, h3⟩ := hb
        exact .manif (ihw _ hw) (ihs _ hs) h2 h3
      · cases h
    · cases h
  | transport x y r ihx ihy =>
    intro a h
    simp only [infer] at h
    split at h
    · rename_i w s w' s' hx hy
      split at h
      · rename_i hb; cases h; exact .transport (ihx _ hx) (ihy _ hy) (List.contains_iff_mem.mp hb)
      · cases h
    · cases h
  | histEmpty x ihx =>
    intro a h
    simp only [infer] at h
    cases hx : infer E Γ x with
    | none => rw [hx] at h; cases h
    | some b => rw [hx] at h; cases h; exact .histEmpty (ihx _ hx)
  | histExtend hh e ihh =>
    intro a h
    simp only [infer] at h
    split at h
    · rename_i x hx
      split at h
      · rename_i hb; cases h; obtain ⟨r, hr⟩ := hasRcptFor_iff.mp hb; exact .histExtend (ihh _ hx) hr
      · cases h
    · cases h
  | witness p r _ =>
    intro a h
    simp only [infer] at h
    split at h
    · rename_i hb; cases h; exact .witness hc (List.contains_iff_mem.mp hb)
    · cases h
  | refl a' t _ iht =>
    intro a h
    simp only [infer] at h
    split at h
    · rename_i hb; cases h; exact .refl (iht _ (beq_iff_eq.mp hb))
    · cases h
  | compression a' k t u _ iht ihu =>
    intro a h
    simp only [infer] at h
    split at h
    · rename_i hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      split at h
      · rename_i a'' t' u' r o ht hu hk
        split at h
        · rename_i hb2
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hb2
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h4⟩ := hb2
          exact .compression (.intro (.intro (iht _ hb.1) (ihu _ hb.2) h4) (rcptOf_sound hk))
        · cases h
      · cases h
    · cases h
  | _ => intro a h; simp [infer] at h

/-! ## K0-META-006: completeness -/

mutual

/-- A derivable type is the checker's. -/
@[gaimua_req "GM-FML-063"]
theorem infer_complete : ∀ {Γ : Ctx} {t a : Expr}, HasType E Γ t a → infer E Γ t = some a
  | _, _, _, .var hc ha => by simp only [infer]; exact lookupDecl_complete hc ha
  | _, _, _, .world (r := r) _ hi hr => by
    simp only [infer]
    have : hasRcptFor _ _ = true := hasRcptFor_iff.mpr ⟨r, hr⟩
    simp [hi, this]
  | _, _, _, .species (r := r) hw hr => by
    simp only [infer, infer_complete hw]
    have : hasRcptFor _ _ = true := hasRcptFor_iff.mpr ⟨r, hr⟩
    simp [this]
  | _, _, _, .manif hw hs hh hr => by
    simp only [infer, infer_complete hw, infer_complete hs]
    simp [hh, hr]
  | _, _, _, .transport hx hy hr => by
    simp only [infer, infer_complete hx, infer_complete hy]
    simp [hr]
  | _, _, _, .histEmpty hx => by simp [infer, infer_complete hx]
  | _, _, _, .histExtend (r := r) hh hr => by
    simp only [infer, infer_complete hh]
    have : hasRcptFor _ _ = true := hasRcptFor_iff.mpr ⟨r, hr⟩
    simp [this]
  | _, _, _, .witness _ hr => by simp [infer, hr]
  | _, _, _, .refl ht => by simp [infer, infer_complete ht]
  | _, _, _, .compression hce => by
    cases hce with
    | intro hw hk =>
      cases hw with
      | intro ht hu hr =>
        have hc := hasType_ctx ht
        simp only [infer, infer_complete ht, infer_complete hu, beq_self_eq_true, Bool.and_self, ↓reduceIte,
          rcptOf_complete hc hk]
        simp [hr]

end

/-- Sort formation is decided. -/
@[gaimua_req "GM-FML-063"]
theorem sortCheck_sound {Γ : Ctx} (hc : CtxOk E Γ) : ∀ (a : Expr), sortCheck E Γ a = true → SortOk E Γ a := by
  intro a
  induction a with
  | univ i => intro h; exact .univ (by simpa [sortCheck] using h)
  | worldS i => intro h; exact .worldS (by simpa [sortCheck] using h)
  | speciesS w =>
    intro h
    simp only [sortCheck] at h
    split at h
    · rename_i i hw; exact .speciesS (infer_sound hc _ _ hw)
    · cases h
  | manifS w s =>
    intro h
    simp only [sortCheck, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · rename_i i hw; exact .manifS (infer_sound hc _ _ hw) (infer_sound hc _ _ h2)
    · cases h1
  | transS x y =>
    intro h
    simp only [sortCheck, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · rename_i w s hx
      split at h2
      · rename_i w' s' hy; exact .transS (infer_sound hc _ _ hx) (infer_sound hc _ _ hy)
      · cases h2
    · cases h1
  | histS x =>
    intro h
    simp only [sortCheck, Option.isSome_iff_exists] at h
    obtain ⟨b, hb⟩ := h
    exact .histS (infer_sound hc _ _ hb)
  | witnessS p =>
    intro h
    simp only [sortCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
    exact .witnessS h.1 h.2
  | idS a t u iha =>
    intro h
    simp only [sortCheck, Bool.and_eq_true, beq_iff_eq] at h
    exact .idS (iha h.1.1) (infer_sound hc _ _ h.1.2) (infer_sound hc _ _ h.2)
  | compEqS a k t u iha =>
    intro h
    simp only [sortCheck, Bool.and_eq_true, beq_iff_eq] at h
    exact .compEqS (iha h.1.1) (infer_sound hc _ _ h.1.2) (infer_sound hc _ _ h.2)
  | _ => intro h; simp [sortCheck] at h

@[gaimua_req "GM-FML-063"]
theorem sortCheck_complete : ∀ {Γ : Ctx} {a : Expr}, SortOk E Γ a → sortCheck E Γ a = true
  | _, _, .univ h => by simpa [sortCheck] using h
  | _, _, .worldS h => by simpa [sortCheck] using h
  | _, _, .speciesS hw => by simp [sortCheck, infer_complete hw]
  | _, _, .manifS hw hs => by simp [sortCheck, infer_complete hw, infer_complete hs]
  | _, _, .transS hx hy => by simp [sortCheck, infer_complete hx, infer_complete hy]
  | _, _, .histS hx => by simp [sortCheck, infer_complete hx]
  | _, _, .witnessS hk hv => by
    simp only [sortCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
    exact ⟨hk, hv⟩
  | _, _, .idS ha ht hu => by simp [sortCheck, sortCheck_complete ha, infer_complete ht, infer_complete hu]
  | _, _, .compEqS ha ht hu => by simp [sortCheck, sortCheck_complete ha, infer_complete ht, infer_complete hu]

/-- Inversion of context formation at its last entry. -/
theorem ctxOk_snoc {Γ : Ctx} {e : Entry} (h : CtxOk E (Γ ++ [e])) : CtxOk E Γ ∧ entryOk E Γ e = true := by
  generalize hΔ : Γ ++ [e] = Δ at h
  cases h with
  | empty => simp at hΔ
  | var hc ha hx =>
    rename_i Γ' x a
    obtain ⟨rfl, he⟩ := List.append_inj' hΔ.symm rfl
    simp only [List.cons.injEq, and_true] at he
    subst he
    refine ⟨hc, ?_⟩
    simp only [entryOk, sortCheck_complete ha, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true]
    simpa using hx
  | rcpt hc hk hv hb hr =>
    rename_i Γ' r p
    obtain ⟨rfl, he⟩ := List.append_inj' hΔ.symm rfl
    simp only [List.cons.injEq, and_true] at he
    subst he
    refine ⟨hc, ?_⟩
    simp only [entryOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
      Bool.not_eq_eq_eq_not, Bool.not_true]
    exact ⟨⟨⟨hk, hv⟩, hb⟩, by simpa using hr⟩

theorem okRev_iff : ∀ (L : List Entry), okRev E L = true ↔ CtxOk E L.reverse
  | [] => ⟨fun _ => .empty, fun _ => rfl⟩
  | e :: rest => by
    have ih := okRev_iff rest
    simp only [okRev, Bool.and_eq_true, List.reverse_cons]
    constructor
    · rintro ⟨h1, h2⟩
      have hc := ih.mp h1
      cases e with
      | decl x a =>
        simp only [entryOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h2
        exact .var hc (sortCheck_sound hc _ h2.1) (by simpa using h2.2)
      | rcpt r p =>
        simp only [entryOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
          Bool.not_eq_eq_eq_not, Bool.not_true] at h2
        exact .rcpt hc h2.1.1.1 h2.1.1.2 h2.1.2 (by simpa using h2.2)
    · intro h
      obtain ⟨hc, he⟩ := ctxOk_snoc h
      exact ⟨ih.mpr hc, he⟩

/-- Context formation is decided. -/
@[gaimua_req "GM-FML-063"]
theorem ctxCheck_iff (Γ : Ctx) : ctxCheck E Γ = true ↔ CtxOk E Γ := by
  unfold ctxCheck
  have := okRev_iff (E := E) Γ.reverse
  rwa [List.reverse_reverse] at this

/-- K0-META-007: definitional equality of the declared fragment is decided by `defEqB`. -/
@[gaimua_req "GM-FML-059" "GM-FML-063"]
theorem defEqB_iff (Γ : Ctx) (t u a : Expr) : defEqB E Γ t u a = true ↔ DefEq E Γ t u a := by
  rw [defEq_iff]
  unfold defEqB
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hc, rfl⟩, hi⟩; exact ⟨rfl, infer_sound ((ctxCheck_iff Γ).mp hc) _ _ hi⟩
  · rintro ⟨rfl, ht⟩; exact ⟨⟨(ctxCheck_iff Γ).mpr (hasType_ctx ht), rfl⟩, infer_complete ht⟩

end GaiMua.K0
