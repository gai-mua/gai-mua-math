module

public import GaiMua.Core.Formal.K0.Checker

/-!
# AURORA-K0: substitution (K0-META-003)

The obligation of [S01, Vol. III, §70.10.1, p. 9418] and §70.19 (K0-META-003): "If `Γ, x:A, Δ ⊢ t : B` and `Γ ⊢ u : A`,
then `Γ, Δ[u/x] ⊢ t[u/x] : B[u/x]`" (`Meta003`).

**As stated, it is false** (`meta003_refuted`). The source itself says that "a receipt for `Equivalent(A,x,y)` cannot be
transplanted to `Equivalent(A,u,y)` merely because `u` is substituted for `x`; … a new exact receipt is required"
(§70.10.1): under a receipt policy that binds a receipt to its exact statement, a receipt in `Δ` whose statement
mentions `x` is not bound after the substitution, so `Γ, Δ[u/x]` is not a well-formed context and nothing is typed in
it. The counterexample is decided by the kernel.

**Corrected statement, proved** (`subst_last`): substitution for the most recent declaration preserves typing:
`Γ, x:A ⊢ t : B` and `Γ ⊢ u : A` give `Γ ⊢ t[u/x] : B[u/x]`. The proof uses that every receipt and declaration of `Γ`
mentions only variables declared in `Γ` (`ctx_vars`), so the substitution leaves them unchanged.
-/

@[expose] public section

namespace GaiMua.K0

open Expr

variable {E : Edition}

def Entry.expr : Entry → Expr
  | .decl _ a => a
  | .rcpt _ p => p

def Entry.subst (x : String) (u : Expr) : Entry → Entry
  | .decl y a => .decl y (Expr.subst x u a)
  | .rcpt r p => .rcpt r (Expr.subst x u p)

/-- The substitution property as the source states it. -/
def Meta003 (E : Edition) : Prop :=
  ∀ (Γ Δ : Ctx) (x : String) (a t b u : Expr), HasType E (Γ ++ [Entry.decl x a] ++ Δ) t b → HasType E Γ u a →
    HasType E (Γ ++ Δ.map (Entry.subst x u)) (Expr.subst x u t) (Expr.subst x u b)

/-! ## The counterexample -/

namespace Counterexample

def P : Expr := equivalent (worldS 0) (var "x") (var "x")

/-- A receipt policy binding each receipt to its exact statement. -/
def E0 : Edition :=
  ⟨31, fun r p => (r == "rw" && p == lawAdm 0 "L") || (r == "q" && p == P), fun _ _ _ _ => true⟩

def Γ : Ctx := [.rcpt "rw" (lawAdm 0 "L")]
def Δ : Ctx := [.rcpt "q" P]
def u : Expr := world 0 "L"

theorem premise_ctx : ctxCheck E0 (Γ ++ [Entry.decl "x" (worldS 0)] ++ Δ) = true := by decide +kernel
theorem premise_type : infer E0 (Γ ++ [Entry.decl "x" (worldS 0)] ++ Δ) (var "x") = some (worldS 0) := by decide +kernel
theorem premise_u_ctx : ctxCheck E0 Γ = true := by decide +kernel
theorem premise_u : infer E0 Γ u = some (worldS 0) := by decide +kernel
/-- The substituted context is not well formed: the receipt `q` is bound to `Equivalent(World 0, x, x)` only. -/
theorem conclusion_ctx : ctxCheck E0 (Γ ++ Δ.map (Entry.subst "x" u)) = false := by decide +kernel

end Counterexample

open Counterexample in
/-- K0-META-003 as stated is refuted by a machine-checked counterexample (recorded as a correction to the source). -/
@[gaimua_req "GM-FML-063"]
theorem meta003_refuted : ¬ Meta003 E0 := by
  intro h
  have ht := infer_sound ((ctxCheck_iff _).mp premise_ctx) _ _ premise_type
  have hu := infer_sound ((ctxCheck_iff _).mp premise_u_ctx) _ _ premise_u
  have := hasType_ctx (h Γ Δ "x" (worldS 0) (var "x") (worldS 0) u ht hu)
  have := (ctxCheck_iff _).mpr this
  rw [conclusion_ctx] at this
  cases this

/-! ## Regularity: what a context mentions is declared in it -/

theorem declared_sub_names (Γ : Ctx) : ∀ v ∈ Γ.declared, v ∈ Γ.names := by
  intro v hv
  simp only [Ctx.declared, List.mem_filterMap] at hv
  obtain ⟨e, he, hv⟩ := hv
  cases e with
  | decl y a => simp only [Option.some.injEq] at hv; subst hv; exact List.mem_map_of_mem he
  | rcpt _ _ => simp at hv

theorem declared_mono {Γ Δ : Ctx} : ∀ v ∈ Γ.declared, v ∈ (Γ ++ Δ).declared := by
  intro v hv
  simp only [Ctx.declared, List.filterMap_append, List.mem_append]
  exact .inl hv

mutual

theorem sort_vars : ∀ {Γ : Ctx} {a : Expr}, SortOk E Γ a → ∀ v ∈ a.vars, v ∈ Γ.declared
  | _, _, .univ _ => by simp [vars]
  | _, _, .worldS _ => by simp [vars]
  | _, _, .speciesS hw => by simpa [vars] using (type_vars hw).1
  | _, _, .manifS hw hs => by
    intro v hv; simp only [vars, List.mem_append] at hv
    rcases hv with hv | hv
    · exact (type_vars hw).1 v hv
    · exact (type_vars hs).1 v hv
  | _, _, .transS hx hy => by
    intro v hv; simp only [vars, List.mem_append] at hv
    rcases hv with hv | hv
    · exact (type_vars hx).1 v hv
    · exact (type_vars hy).1 v hv
  | _, _, .histS hx => by simpa [vars] using (type_vars hx).1
  | _, _, .witnessS _ hv => by simpa [vars] using hv
  | _, _, .idS ha ht hu => by
    intro v hv; simp only [vars, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact sort_vars ha v hv
    · exact (type_vars ht).1 v hv
    · exact (type_vars hu).1 v hv
  | _, _, .compEqS ha ht hu => by
    intro v hv; simp only [vars, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact sort_vars ha v hv
    · exact (type_vars ht).1 v hv
    · exact (type_vars hu).1 v hv

theorem ctx_vars : ∀ {Γ : Ctx}, CtxOk E Γ → ∀ e ∈ Γ, ∀ v ∈ e.expr.vars, v ∈ Γ.declared
  | _, .empty => by simp
  | _, .var (Γ := Γ) (x := x) (a := a) hc ha _ => by
    intro e he v hv
    rw [declared_append_decl]
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_left _ (ctx_vars hc e he v hv)
    · simp only [List.mem_singleton] at he; subst he
      exact List.mem_append_left _ (sort_vars ha v hv)
  | _, .rcpt (Γ := Γ) (r := r) (p := p) hc _ hpv _ _ => by
    intro e he v hv
    rw [declared_append_rcpt]
    rcases List.mem_append.mp he with he | he
    · exact ctx_vars hc e he v hv
    · simp only [List.mem_singleton] at he; subst he; exact hpv v hv

theorem type_vars : ∀ {Γ : Ctx} {t a : Expr}, HasType E Γ t a → (∀ v ∈ t.vars, v ∈ Γ.declared) ∧ ∀ v ∈ a.vars, v ∈ Γ.declared
  | _, _, _, .var (Γ := Γ) (x := x) (a := a) hc ha => by
    refine ⟨?_, fun v hv => ctx_vars hc _ ha v hv⟩
    simp only [vars, List.mem_singleton]
    rintro v rfl
    simp only [Ctx.declared, List.mem_filterMap]
    exact ⟨_, ha, rfl⟩
  | _, _, _, .world .. => by simp [vars]
  | _, _, _, .species hw _ => by
    refine ⟨?_, ?_⟩ <;> simpa [vars] using (type_vars hw).1
  | _, _, _, .manif hw hs _ _ => by
    have h1 := (type_vars hw).1; have h2 := (type_vars hs).1
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩ <;> simp only [vars, List.mem_append] at hv <;>
      rcases hv with hv | hv <;> first | exact h1 v hv | exact h2 v hv
  | _, _, _, .transport hx hy _ => by
    have h1 := (type_vars hx).1; have h2 := (type_vars hy).1
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩ <;> simp only [vars, List.mem_append] at hv <;>
      rcases hv with hv | hv <;> first | exact h1 v hv | exact h2 v hv
  | _, _, _, .histEmpty hx => by
    refine ⟨?_, ?_⟩ <;> simpa [vars] using (type_vars hx).1
  | _, _, _, .histExtend hh _ => by
    refine ⟨?_, ?_⟩
    · simpa [vars] using (type_vars hh).1
    · simpa [vars] using (type_vars hh).2
  | _, _, _, .witness hc hr => by
    have := ctx_vars hc _ hr
    refine ⟨?_, ?_⟩ <;> simpa [vars, Entry.expr] using this
  | _, _, _, .refl ht => by
    have h1 := (type_vars ht).1; have h2 := (type_vars ht).2
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩ <;> simp only [vars, List.mem_append] at hv
    · rcases hv with hv | hv
      · exact h2 v hv
      · exact h1 v hv
    · rcases hv with (hv | hv) | hv
      · exact h2 v hv
      · exact h1 v hv
      · exact h1 v hv
  | _, _, _, .compression hce => by
    obtain ⟨h1, h3, h2⟩ := compEq_vars hce
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩ <;> simp only [vars, List.mem_append] at hv <;>
      rcases hv with (hv | hv) | hv <;> first | exact h2 v hv | exact h1 v hv | exact h3 v hv

theorem witEq_vars : ∀ {Γ : Ctx} {t u a : Expr} {r : Ref}, WitEqJ E Γ t u a r →
    (∀ v ∈ t.vars, v ∈ Γ.declared) ∧ (∀ v ∈ u.vars, v ∈ Γ.declared) ∧ ∀ v ∈ a.vars, v ∈ Γ.declared
  | _, _, _, _, _, .intro ht hu _ => ⟨(type_vars ht).1, (type_vars hu).1, (type_vars ht).2⟩

theorem compEq_vars : ∀ {Γ : Ctx} {t u a : Expr} {k : Ref}, CompEqJ E Γ t u a k →
    (∀ v ∈ t.vars, v ∈ Γ.declared) ∧ (∀ v ∈ u.vars, v ∈ Γ.declared) ∧ ∀ v ∈ a.vars, v ∈ Γ.declared
  | _, _, _, _, _, .intro hw _ => witEq_vars hw

end


/-! ## The corrected statement: substitution for the last declaration -/

theorem rcpt_of_mem {Γ : Ctx} {x : String} {a p : Expr} {r : Ref} (h : Entry.rcpt r p ∈ Γ ++ [Entry.decl x a]) :
    Entry.rcpt r p ∈ Γ := by
  simpa using h

/-- The variables of a receipt or declaration of `Γ`, as a membership fact. -/
theorem fresh_of {Γ : Ctx} {x : String} (hfr : ∀ e ∈ Γ, x ∉ e.expr.vars) {e : Entry} (h : e ∈ Γ) : x ∉ e.expr.vars :=
  hfr e h

mutual

theorem hasType_subst {Γ : Ctx} {x : String} {a u : Expr} (hfr : ∀ e ∈ Γ, x ∉ e.expr.vars) (hc : CtxOk E Γ)
    (hu : HasType E Γ u a) (hxn : x ∉ Γ.names) (ha : x ∉ a.vars) :
    ∀ {Γ' : Ctx} {t b : Expr}, HasType E Γ' t b → Γ' = Γ ++ [.decl x a] → HasType E Γ (Expr.subst x u t) (Expr.subst x u b)
  | _, _, _, .var (x := y) (a := A) _ hy, rfl => by
    rcases List.mem_append.mp hy with hy1 | hy1
    · have hyx : y ≠ x := fun e => hxn (e ▸ List.mem_map_of_mem (f := Entry.name) hy1)
      have hA : x ∉ A.vars := fresh_of hfr hy1
      simp only [subst, beq_iff_eq, hyx, ↓reduceIte]
      rw [subst_fresh x u A hA]
      exact .var hc hy1
    · simp only [List.mem_singleton, Entry.decl.injEq] at hy1
      rw [hy1.1, hy1.2]
      simp only [subst, beq_self_eq_true, ↓reduceIte]
      rw [subst_fresh x u _ ha]
      exact hu
  | _, _, _, .world _ hi hr, rfl => by
    simp only [subst]; exact .world hc hi (rcpt_of_mem hr)
  | _, _, _, .species hw hr, rfl => by
    have hr' := rcpt_of_mem hr
    have hf := fresh_of hfr hr'
    simp only [Entry.expr, vars] at hf
    have ih := hasType_subst hfr hc hu hxn ha hw rfl
    simp only [subst] at ih ⊢
    rw [subst_fresh x u _ hf] at ih ⊢
    exact .species ih hr'
  | _, _, _, .manif hw hs hh hr, rfl => by
    have hr' := rcpt_of_mem hr
    have hf := fresh_of hfr hr'
    simp only [Entry.expr, vars, List.mem_append, not_or] at hf
    have ihw := hasType_subst hfr hc hu hxn ha hw rfl
    have ihs := hasType_subst hfr hc hu hxn ha hs rfl
    simp only [subst] at ihw ihs ⊢
    rw [subst_fresh x u _ hf.1, subst_fresh x u _ hf.2] at ihs ⊢
    rw [subst_fresh x u _ hf.1] at ihw
    exact .manif ihw ihs hh hr'
  | _, _, _, .transport hp hq hr, rfl => by
    have hr' := rcpt_of_mem hr
    have hf := fresh_of hfr hr'
    simp only [Entry.expr, vars, List.mem_append, not_or] at hf
    have ihp := hasType_subst hfr hc hu hxn ha hp rfl
    have ihq := hasType_subst hfr hc hu hxn ha hq rfl
    simp only [subst] at ihp ihq ⊢
    rw [subst_fresh x u _ hf.1] at ihp
    rw [subst_fresh x u _ hf.2] at ihq
    rw [subst_fresh x u _ hf.1, subst_fresh x u _ hf.2]
    exact .transport ihp ihq hr'
  | _, _, _, .histEmpty hp, rfl => by
    have ih := hasType_subst hfr hc hu hxn ha hp rfl
    simp only [subst]
    exact .histEmpty ih
  | _, _, _, .histExtend hh hr, rfl => by
    have hr' := rcpt_of_mem hr
    have hf := fresh_of hfr hr'
    simp only [Entry.expr, vars] at hf
    have ih := hasType_subst hfr hc hu hxn ha hh rfl
    simp only [subst] at ih ⊢
    rw [subst_fresh x u _ hf] at ih ⊢
    exact .histExtend ih hr'
  | _, _, _, .witness _ hr, rfl => by
    have hr' := rcpt_of_mem hr
    have hf := fresh_of hfr hr'
    simp only [Entry.expr] at hf
    simp only [subst]
    rw [subst_fresh x u _ hf]
    exact .witness hc hr'
  | _, _, _, .refl ht, rfl => by
    have ih := hasType_subst hfr hc hu hxn ha ht rfl
    simp only [subst]
    exact .refl ih
  | _, _, _, .compression hce, rfl => by
    have ih := compEq_subst hfr hc hu hxn ha hce rfl
    simp only [subst]
    exact .compression ih

theorem witEq_subst {Γ : Ctx} {x : String} {a u : Expr} (hfr : ∀ e ∈ Γ, x ∉ e.expr.vars) (hc : CtxOk E Γ)
    (hu : HasType E Γ u a) (hxn : x ∉ Γ.names) (ha : x ∉ a.vars) :
    ∀ {Γ' : Ctx} {t t' b : Expr} {r : Ref}, WitEqJ E Γ' t t' b r → Γ' = Γ ++ [.decl x a] →
      WitEqJ E Γ (Expr.subst x u t) (Expr.subst x u t') (Expr.subst x u b) r
  | _, _, _, _, _, .intro ht ht' hr, rfl => by
    have hr' := rcpt_of_mem hr
    have hf := fresh_of hfr hr'
    simp only [Entry.expr, vars, List.mem_append, not_or] at hf
    have ih := hasType_subst hfr hc hu hxn ha ht rfl
    have ih' := hasType_subst hfr hc hu hxn ha ht' rfl
    rw [subst_fresh x u _ hf.1.1, subst_fresh x u _ hf.1.2, subst_fresh x u _ hf.2] at *
    exact .intro ih ih' hr'

theorem compEq_subst {Γ : Ctx} {x : String} {a u : Expr} (hfr : ∀ e ∈ Γ, x ∉ e.expr.vars) (hc : CtxOk E Γ)
    (hu : HasType E Γ u a) (hxn : x ∉ Γ.names) (ha : x ∉ a.vars) :
    ∀ {Γ' : Ctx} {t t' b : Expr} {k : Ref}, CompEqJ E Γ' t t' b k → Γ' = Γ ++ [.decl x a] →
      CompEqJ E Γ (Expr.subst x u t) (Expr.subst x u t') (Expr.subst x u b) k
  | _, _, _, _, _, .intro hw hk, rfl => by
    have hk' := rcpt_of_mem hk
    have hf := fresh_of hfr hk'
    simp only [Entry.expr, vars, List.mem_append, not_or] at hf
    have ih := witEq_subst hfr hc hu hxn ha hw rfl
    rw [subst_fresh x u _ hf.1.1, subst_fresh x u _ hf.1.2, subst_fresh x u _ hf.2] at *
    exact .intro ih hk'

end

/-- K0-META-003, corrected: substitution of a term of type `A` for the last declaration `x : A` preserves typing. -/
@[gaimua_req "GM-FML-063"]
theorem subst_last {Γ : Ctx} {x : String} {a t b u : Expr} (ht : HasType E (Γ ++ [.decl x a]) t b)
    (hu : HasType E Γ u a) : HasType E Γ (Expr.subst x u t) (Expr.subst x u b) := by
  obtain ⟨hc, he⟩ := ctxOk_snoc (hasType_ctx ht)
  simp only [entryOk, Bool.and_eq_true] at he
  obtain ⟨hs, hn⟩ := he
  have hxn : x ∉ Γ.names := by simpa using hn
  have hfr : ∀ e ∈ Γ, x ∉ e.expr.vars := fun e he hx => hxn (declared_sub_names Γ x (ctx_vars hc e he x hx))
  have ha : x ∉ a.vars := fun hx => hxn (declared_sub_names Γ x (sort_vars (sortCheck_sound hc _ hs) x hx))
  exact hasType_subst hfr hc hu hxn ha ht rfl


/-! ## K0-META-014: a receipt cannot be transplanted -/

/-- A receipt name supports one statement in a well-formed context; it cannot witness another. -/
@[gaimua_req "GM-FML-063"]
theorem no_transplant {Γ : Ctx} (hc : CtxOk E Γ) {r : Ref} {p p' : Expr} (hr : Entry.rcpt r p ∈ Γ) (hne : p' ≠ p) :
    ¬ HasType E Γ (witness p' r) (witnessS p') := by
  intro h
  cases h with
  | witness _ hr' => exact hne (rcpt_unique hc hr' hr)

/-- K0-META-014: substitution that changes a receipt's statement does not carry the receipt's authority to the new
statement. -/
@[gaimua_req "GM-FML-063"]
theorem no_transplant_subst {Γ : Ctx} (hc : CtxOk E Γ) {r : Ref} {p u : Expr} {x : String} (hr : Entry.rcpt r p ∈ Γ)
    (hchg : Expr.subst x u p ≠ p) : ¬ HasType E Γ (witness (Expr.subst x u p) r) (witnessS (Expr.subst x u p)) :=
  no_transplant hc hr hchg

end GaiMua.K0
