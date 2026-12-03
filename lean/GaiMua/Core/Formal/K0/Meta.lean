module

public import GaiMua.Core.Formal.K0.Rules

/-!
# AURORA-K0: metatheory (Problem 7, K0-META-002, -007, -008, -009)

* **K0-META-002** (`lookup_unique`, `names_nodup`): in a well-formed context names are pairwise distinct, so lookup of
  a variable or a receipt name returns one entry, and extension is a function of the context.
* **Regularity** (`hasType_ctx`): a typing derivation lives in a well-formed context.
* **Uniqueness of types** (`type_unique`), and from it **K0-META-008** (`world_level_unique`, `univ_level_unique`): a
  term has at most one type, so no term is classified at two universe or world levels — there is no cumulativity.
* **K0-META-007** (`defEq_iff`, `defEqB_iff`): the declarative definitional equality relates exactly a well-typed term
  to itself (the rules are reflexivity, symmetry and transitivity, with no congruence or computation), so it is
  decided by syntactic equality and the algorithmic type of `GaiMua.K0.Checker`.
* **K0-META-009** (`noncollapse`, `Judgment.tag_injective`, `Judgment.subst_kind`): a witnessed equivalence or a
  compression equality between distinct terms never yields a definitional equality; the three serialised variants
  have distinct tags, and substitution and replay preserve the variant.
-/

@[expose] public section

namespace GaiMua.K0

open Expr

variable {E : Edition}

theorem names_append (Γ : Ctx) (e : Entry) : (Γ ++ [e]).names = Γ.names ++ [e.name] := by
  simp [Ctx.names]

theorem declared_append_decl (Γ : Ctx) (x : String) (a : Expr) :
    (Γ ++ [Entry.decl x a]).declared = Γ.declared ++ [x] := by
  simp [Ctx.declared, List.filterMap_append]

theorem declared_append_rcpt (Γ : Ctx) (r : Ref) (p : Expr) : (Γ ++ [Entry.rcpt r p]).declared = Γ.declared := by
  simp [Ctx.declared, List.filterMap_append]

/-- Names in a well-formed context are distinct. -/
theorem names_nodup : ∀ {Γ : Ctx}, CtxOk E Γ → Γ.names.Nodup
  | _, .empty => List.nodup_nil
  | _, .var (Γ := Γ) (x := x) (a := a) h _ hx => by
    rw [names_append]
    refine List.nodup_append.mpr ⟨names_nodup h, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro b hb c hc
    simp only [List.mem_singleton] at hc
    subst hc
    intro e; subst e; exact hx (by simpa [Entry.name] using hb)
  | _, .rcpt (Γ := Γ) (r := r) (p := p) h _ _ _ hr => by
    rw [names_append]
    refine List.nodup_append.mpr ⟨names_nodup h, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro b hb c hc
    simp only [List.mem_singleton] at hc
    subst hc
    intro e; subst e; exact hr (by simpa [Entry.name] using hb)

theorem entry_unique (Γ : Ctx) (hn : Γ.names.Nodup) : ∀ e₁ ∈ Γ, ∀ e₂ ∈ Γ, e₁.name = e₂.name → e₁ = e₂ := by
  induction Γ with
  | nil => simp
  | cons a l ih =>
    intro e₁ h₁ e₂ h₂ he
    simp only [Ctx.names, List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h₁ with g₁ | g₁ <;> rcases List.mem_cons.mp h₂ with g₂ | g₂
    · rw [g₁, g₂]
    · exact absurd (by rw [← g₁, he]; exact List.mem_map_of_mem g₂) hn.1
    · exact absurd (by rw [← g₂, ← he]; exact List.mem_map_of_mem g₁) hn.1
    · exact ih hn.2 e₁ g₁ e₂ g₂ he

/-- K0-META-002: lookup is deterministic. -/
@[gaimua_req "GM-FML-063"]
theorem lookup_unique {Γ : Ctx} (h : CtxOk E Γ) {x : String} {a b : Expr} (ha : Entry.decl x a ∈ Γ)
    (hb : Entry.decl x b ∈ Γ) : a = b := by
  have := entry_unique Γ (names_nodup h) _ ha _ hb rfl
  cases this; rfl

theorem rcpt_unique {Γ : Ctx} (h : CtxOk E Γ) {r : Ref} {p q : Expr} (hp : Entry.rcpt r p ∈ Γ)
    (hq : Entry.rcpt r q ∈ Γ) : p = q := by
  have := entry_unique Γ (names_nodup h) _ hp _ hq rfl
  cases this; rfl

mutual

/-- Regularity: a typing derivation lives in a well-formed context. -/
theorem hasType_ctx : ∀ {Γ : Ctx} {t a : Expr}, HasType E Γ t a → CtxOk E Γ
  | _, _, _, .var h _ => h
  | _, _, _, .world h _ _ => h
  | _, _, _, .species h _ => hasType_ctx h
  | _, _, _, .manif h _ _ _ => hasType_ctx h
  | _, _, _, .transport h _ _ => hasType_ctx h
  | _, _, _, .histEmpty h => hasType_ctx h
  | _, _, _, .histExtend h _ => hasType_ctx h
  | _, _, _, .witness h _ => h
  | _, _, _, .refl h => hasType_ctx h
  | _, _, _, .compression h => compEq_ctx h

theorem witEq_ctx : ∀ {Γ : Ctx} {t u a : Expr} {r : Ref}, WitEqJ E Γ t u a r → CtxOk E Γ
  | _, _, _, _, _, .intro h _ _ => hasType_ctx h

theorem compEq_ctx : ∀ {Γ : Ctx} {t u a : Expr} {k : Ref}, CompEqJ E Γ t u a k → CtxOk E Γ
  | _, _, _, _, _, .intro h _ => witEq_ctx h

end

/-- Uniqueness of types. -/
theorem type_unique : ∀ {Γ : Ctx} {t a b : Expr}, HasType E Γ t a → HasType E Γ t b → a = b
  | _, _, _, _, .var hc ha, h2 => by cases h2 with | var _ hb => exact lookup_unique hc ha hb
  | _, _, _, _, .world .., h2 => by cases h2; rfl
  | _, _, _, _, .species .., h2 => by cases h2; rfl
  | _, _, _, _, .manif .., h2 => by cases h2; rfl
  | _, _, _, _, .transport .., h2 => by cases h2; rfl
  | _, _, _, _, .histEmpty _, h2 => by cases h2; rfl
  | _, _, _, _, .histExtend h _, h2 => by
    cases h2 with
    | histExtend h' _ =>
      have := type_unique h h'
      cases this; rfl
  | _, _, _, _, .witness .., h2 => by cases h2; rfl
  | _, _, _, _, .refl _, h2 => by cases h2; rfl
  | _, _, _, _, .compression _, h2 => by cases h2; rfl

/-- K0-META-008: no term is classified at two world levels. -/
@[gaimua_req "GM-FML-057" "GM-FML-063"]
theorem world_level_unique {Γ : Ctx} {t : Expr} {i j : Nat} (hi : HasType E Γ t (worldS i))
    (hj : HasType E Γ t (worldS j)) : i = j := by
  have := type_unique hi hj
  cases this; rfl

/-- K0-META-008: no term is classified at two universe levels. -/
@[gaimua_req "GM-FML-057" "GM-FML-063"]
theorem univ_level_unique {Γ : Ctx} {t : Expr} {i j : Nat} (hi : HasType E Γ t (univ i))
    (hj : HasType E Γ t (univ j)) : i = j := by
  have := type_unique hi hj
  cases this; rfl

/-- K0-META-008: a universe or world sort is formed exactly below the maximum level. -/
@[gaimua_req "GM-FML-057"]
theorem univ_sort_iff {Γ : Ctx} {i : Nat} : SortOk E Γ (univ i) ↔ i < E.maxLevel :=
  ⟨fun h => by cases h; assumption, fun h => .univ h⟩

/-- K0-META-007: definitional equality relates exactly a well-typed term to itself. -/
@[gaimua_req "GM-FML-059" "GM-FML-063"]
theorem defEq_iff {Γ : Ctx} {t u a : Expr} : DefEq E Γ t u a ↔ t = u ∧ HasType E Γ t a := by
  constructor
  · intro h
    induction h with
    | refl ht => exact ⟨rfl, ht⟩
    | symm _ ih => obtain ⟨rfl, ht⟩ := ih; exact ⟨rfl, ht⟩
    | trans _ _ ih1 ih2 => obtain ⟨rfl, ht⟩ := ih1; obtain ⟨rfl, _⟩ := ih2; exact ⟨rfl, ht⟩
  · rintro ⟨rfl, ht⟩; exact .refl ht

/-- K0-META-009: a witnessed equivalence or a compression equality between distinct terms never yields a
definitional equality. -/
@[gaimua_req "GM-FML-058" "GM-FML-063"]
theorem noncollapse {Γ : Ctx} {t u a : Expr} (hne : t ≠ u) : ¬ DefEq E Γ t u a := fun h =>
  hne (defEq_iff.mp h).1

/-- The three serialised judgment variants (§70.8). -/
inductive Judgment where
  | defEq (t u a : Expr)
  | witEq (t u a : Expr) (r : Ref)
  | compEq (t u a : Expr) (k : Ref)
  deriving DecidableEq, Repr

def Judgment.tag : Judgment → String
  | .defEq .. => "DEF_EQ"
  | .witEq .. => "WIT_EQV"
  | .compEq .. => "COMP_EQ"

def Judgment.variant : Judgment → Nat
  | .defEq .. => 0
  | .witEq .. => 1
  | .compEq .. => 2

def Judgment.subst (x : String) (v : Expr) : Judgment → Judgment
  | .defEq t u a => .defEq (Expr.subst x v t) (Expr.subst x v u) (Expr.subst x v a)
  | .witEq t u a r => .witEq (Expr.subst x v t) (Expr.subst x v u) (Expr.subst x v a) r
  | .compEq t u a k => .compEq (Expr.subst x v t) (Expr.subst x v u) (Expr.subst x v a) k

/-- K0-META-009: the variants have distinct tags. -/
@[gaimua_req "GM-FML-058"]
theorem Judgment.tag_injective (j₁ j₂ : Judgment) (h : j₁.tag = j₂.tag) : j₁.variant = j₂.variant := by
  cases j₁ <;> cases j₂ <;> simp_all [Judgment.tag, Judgment.variant]

/-- K0-META-009: substitution preserves the variant. -/
@[gaimua_req "GM-FML-058"]
theorem Judgment.subst_kind (x : String) (v : Expr) (j : Judgment) : (j.subst x v).variant = j.variant := by
  cases j <;> rfl

end GaiMua.K0
