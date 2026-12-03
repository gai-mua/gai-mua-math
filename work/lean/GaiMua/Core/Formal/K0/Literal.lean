module

public import GaiMua.Core.Formal.K0.Checker

/-!
# AURORA-K0: the literal rule reading against the checker's reading

The formation rules of [S01, Vol. III, §70.7] print the receipt as the last entry of the conclusion context:
"`Γ, r supports P ⊢ world(i,ℓ) : World(i)`", with premises in `Γ`. K0 performs no implicit weakening (§70.6). The
checker of §70.17 instead asks that the exact receipt be present in the context (`requireReceipt(Gamma, P, …)`). The
rules of `GaiMua.Core.Formal.K0.Rules` follow the checker; `LHasType` here follows the print.

* `literal_sub`: every literal derivation is a derivation of the checker's reading. The proof uses right
  weakening for the checker's reading (`weaken`), which holds for it (the source registers that structural lemma as
  open, §70.6).
* `Example.literal_rejects`: the converse fails, on the source's own worked derivation (§70.13.1). With the context
  `rL, rP, rM` the checker's reading types `manif(W,S,d,rM,h0) : Manif(W,S)` (`Example.checker_accepts`); the literal
  reading cannot, because step 8 needs `W : World(0)` in `rL, rP`, and the literal world rule types `W` only in a
  context whose last entry is `rL`. The worked derivation is therefore derivable only under the checker's reading;
  this is recorded for S3.5 as a correction of the printed rules.
-/

@[expose] public section

namespace GaiMua.K0

open Expr

variable (E : Edition)

/-- The formation rules as printed in §§70.6–70.7. -/
inductive LHasType : Ctx → Expr → Expr → Prop
  | var {Γ : Ctx} {x : String} {a : Expr} : CtxOk E Γ → Entry.decl x a ∈ Γ → LHasType Γ (var x) a
  | world {Γ : Ctx} {i : Nat} {l r : Ref} : CtxOk E (Γ ++ [.rcpt r (lawAdm i l)]) → i < E.maxLevel →
      LHasType (Γ ++ [.rcpt r (lawAdm i l)]) (world i l) (worldS i)
  | species {Γ : Ctx} {w : Expr} {i : Nat} {p r : Ref} : LHasType Γ w (worldS i) →
      CtxOk E (Γ ++ [.rcpt r (specPredAdm w p)]) →
      LHasType (Γ ++ [.rcpt r (specPredAdm w p)]) (species w p) (speciesS w)
  | manif {Γ : Ctx} {w s : Expr} {i : Nat} {d r h : Ref} : LHasType Γ w (worldS i) → LHasType Γ s (speciesS w) →
      E.histSubject h w s d = true → CtxOk E (Γ ++ [.rcpt r (member d w s)]) →
      LHasType (Γ ++ [.rcpt r (member d w s)]) (manif w s d r h) (manifS w s)
  | transport {Γ : Ctx} {x y w s w' s' : Expr} {r : Ref} : LHasType Γ x (manifS w s) → LHasType Γ y (manifS w' s') →
      CtxOk E (Γ ++ [.rcpt r (transAdm x y)]) → LHasType (Γ ++ [.rcpt r (transAdm x y)]) (transport x y r) (transS x y)
  | histEmpty {Γ : Ctx} {x a : Expr} : LHasType Γ x a → LHasType Γ (histEmpty x) (histS x)
  | histExtend {Γ : Ctx} {h x : Expr} {e r : Ref} : LHasType Γ h (histS x) →
      CtxOk E (Γ ++ [.rcpt r (eventAdm x e)]) → LHasType (Γ ++ [.rcpt r (eventAdm x e)]) (histExtend h e) (histS x)

variable {E}

/-! ## Right weakening for the checker's reading -/

mutual

/-- A derivation stays valid under a well-formed right extension of its context. -/
@[gaimua_req "GM-FML-063"]
theorem weaken : ∀ {Γ : Ctx} {t a : Expr} {e : Entry}, HasType E Γ t a → CtxOk E (Γ ++ [e]) → HasType E (Γ ++ [e]) t a
  | _, _, _, _, .var _ ha, h => .var h (List.mem_append_left _ ha)
  | _, _, _, _, .world _ hi hr, h => .world h hi (List.mem_append_left _ hr)
  | _, _, _, _, .species hw hr, h => .species (weaken hw h) (List.mem_append_left _ hr)
  | _, _, _, _, .manif hw hs hh hr, h => .manif (weaken hw h) (weaken hs h) hh (List.mem_append_left _ hr)
  | _, _, _, _, .transport hx hy hr, h => .transport (weaken hx h) (weaken hy h) (List.mem_append_left _ hr)
  | _, _, _, _, .histEmpty hx, h => .histEmpty (weaken hx h)
  | _, _, _, _, .histExtend hh hr, h => .histExtend (weaken hh h) (List.mem_append_left _ hr)
  | _, _, _, _, .witness _ hr, h => .witness h (List.mem_append_left _ hr)
  | _, _, _, _, .refl ht, h => .refl (weaken ht h)
  | _, _, _, _, .compression hce, h => .compression (weakenComp hce h)

theorem weakenWit : ∀ {Γ : Ctx} {t u a : Expr} {r : Ref} {e : Entry}, WitEqJ E Γ t u a r → CtxOk E (Γ ++ [e]) →
    WitEqJ E (Γ ++ [e]) t u a r
  | _, _, _, _, _, _, .intro ht hu hr, h => .intro (weaken ht h) (weaken hu h) (List.mem_append_left _ hr)

theorem weakenComp : ∀ {Γ : Ctx} {t u a : Expr} {k : Ref} {e : Entry}, CompEqJ E Γ t u a k → CtxOk E (Γ ++ [e]) →
    CompEqJ E (Γ ++ [e]) t u a k
  | _, _, _, _, _, _, .intro hw hk, h => .intro (weakenWit hw h) (List.mem_append_left _ hk)

end

theorem lit_ctx : ∀ {Γ : Ctx} {t a : Expr}, LHasType E Γ t a → CtxOk E Γ
  | _, _, _, .var h _ => h
  | _, _, _, .world h _ => h
  | _, _, _, .species _ h => h
  | _, _, _, .manif _ _ _ h => h
  | _, _, _, .transport _ _ h => h
  | _, _, _, .histEmpty h => lit_ctx h
  | _, _, _, .histExtend _ h => h

/-- Every literal derivation is a derivation of the checker's reading. -/
@[gaimua_req "GM-FML-063"]
theorem literal_sub : ∀ {Γ : Ctx} {t a : Expr}, LHasType E Γ t a → HasType E Γ t a
  | _, _, _, .var h ha => .var h ha
  | _, _, _, .world h hi => .world h hi (List.mem_append_right _ List.mem_cons_self)
  | _, _, _, .species hw h => .species (weaken (literal_sub hw) h) (List.mem_append_right _ List.mem_cons_self)
  | _, _, _, .manif hw hs hh h =>
    .manif (weaken (literal_sub hw) h) (weaken (literal_sub hs) h) hh (List.mem_append_right _ List.mem_cons_self)
  | _, _, _, .transport hx hy h =>
    .transport (weaken (literal_sub hx) h) (weaken (literal_sub hy) h) (List.mem_append_right _ List.mem_cons_self)
  | _, _, _, .histEmpty hx => .histEmpty (literal_sub hx)
  | _, _, _, .histExtend hh h => .histExtend (weaken (literal_sub hh) h) (List.mem_append_right _ List.mem_cons_self)

/-! ## Inversion of the literal rules -/

theorem lit_world_inv {Γ : Ctx} {t a : Expr} (h : LHasType E Γ t a) {i : Nat} {l : Ref} (ht : t = world i l) :
    ∃ Γ₀ r, Γ = Γ₀ ++ [.rcpt r (lawAdm i l)] := by
  cases h <;> simp at ht
  obtain ⟨rfl, rfl⟩ := ht
  exact ⟨_, _, rfl⟩

theorem lit_manif_inv {Γ : Ctx} {t a : Expr} (h : LHasType E Γ t a) {w s : Expr} {d r hh : Ref}
    (ht : t = manif w s d r hh) :
    ∃ Γ₀ i, Γ = Γ₀ ++ [.rcpt r (member d w s)] ∧ LHasType E Γ₀ w (worldS i) := by
  cases h <;> simp at ht
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ht
  exact ⟨_, _, rfl, by assumption⟩

/-! ## The worked derivation of §70.13.1 -/

namespace Example

def W : Expr := world 0 "ell"
def S : Expr := species W "p"
def m : Expr := manif W S "d" "rM" "h0"

def eL : Entry := .rcpt "rL" (lawAdm 0 "ell")
def eP : Entry := .rcpt "rP" (specPredAdm W "p")
def eM : Entry := .rcpt "rM" (member "d" W S)

/-- The receipt adapter binds the three receipts of §70.13.1, and `h0` resolves to the subject `(W, S, d)`. -/
def E1 : Edition :=
  ⟨31, fun r p => (r == "rL" && p == lawAdm 0 "ell") || (r == "rP" && p == specPredAdm W "p") ||
      (r == "rM" && p == member "d" W S),
    fun h w s d => h == "h0" && w == W && s == S && d == "d"⟩

theorem ctx_ok : ctxCheck E1 ([eL, eP] ++ [eM]) = true := by decide +kernel
theorem infer_m : infer E1 ([eL, eP] ++ [eM]) m = some (manifS W S) := by decide +kernel

/-- The checker's reading derives the worked example. -/
@[gaimua_req "GM-FML-063"]
theorem checker_accepts : HasType E1 ([eL, eP] ++ [eM]) m (manifS W S) :=
  infer_sound ((ctxCheck_iff _).mp ctx_ok) _ _ infer_m

/-- The literal reading does not. -/
@[gaimua_req "GM-FML-063"]
theorem literal_rejects : ¬ LHasType E1 ([eL, eP] ++ [eM]) m (manifS W S) := by
  intro h
  obtain ⟨Γ₀, i, hΓ, hw⟩ := lit_manif_inv h rfl
  obtain ⟨rfl, -⟩ := List.append_inj' hΓ rfl
  obtain ⟨Γ₁, r, hΓ₁⟩ := lit_world_inv hw rfl
  have h2 : [eL] ++ [eP] = Γ₁ ++ [.rcpt r (lawAdm 0 "ell")] := hΓ₁
  have := (List.append_inj' h2 rfl).2
  simp [eP] at this

end Example

end GaiMua.K0
