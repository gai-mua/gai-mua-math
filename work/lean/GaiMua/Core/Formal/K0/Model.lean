module

public import GaiMua.Core.Formal.K0.Literal

/-!
# AURORA-K0: a finite toy model (Problem 8, K0-META-010; K0-MOD-001..010)

A `Toy` structure interprets the seven atomic propositions of [S01, Vol. III, §70.5.3] by tables (§70.18,
`FiniteToyModel`). A sort denotes a set of closed values (`sem`): a world sort holds the worlds whose law bundle the
table admits, a species sort the admitted species of that world, a manifestation sort the manifestations the
membership table admits, a history sort the histories built from the subject by admitted events, a witness sort the
witnesses of propositions true in the table; the identity sort `Id(A,t,u)` holds `refl` exactly when `t` and `u` are
the same value, and a compression sort holds the compression exactly when the table relates the two values and
authorises the compression. An environment satisfies a context when every declared variable takes a value of its
sort and every receipt statement is true in the table (`Sat`).

* **K0-MOD-008, rule validation** (`sound`): every rule of K0 is valid in every such structure, for every edition.
* **K0-META-010** (`Example`): one supplied finite structure is nontrivial: a world sort is inhabited and the
  universe sort is empty (K0-MOD-001); witnessed equivalence relates two distinct worlds whose identity type is
  empty (K0-MOD-004, non-collapse in the model); two distinct history heads share a subject (K0-MOD-005); the worked
  derivation of §70.13.1 is interpreted (`worked`).
* **Receipt-relative consistency** (`witness_inv`, `no_false_witness`): K0 derives a witness only from a receipt in
  its context; in a context satisfied by a structure, no witness of a proposition false in that structure is
  derivable. This is K0-META-011 in the only sense K0's rules support (they derive no proposition beyond their
  receipts). The source's form, consistency relative to a named base theory (`RelativeConsistency`), holds for a
  trivial reason (`k0_consistent`: in the empty context nothing is witnessed); conservativity (K0-META-012) is stated
  as `Conservative` and is not claimed (K0-MOD-010: one structure is not a theorem that
  models exist generally).
* **K0-MOD-009, counterexample search** (`Example.transport_unrelated`): the formation rules admit a transport between
  manifestations of two different worlds with no relation between them; the informal reading of a transport as
  structure-preserving is not enforced by K0, and the failure is kept.
-/

@[expose] public section

namespace GaiMua.K0

open Expr

/-- Tables interpreting the atomic propositions. -/
structure Toy where
  law : Nat → Ref → Bool
  spec : Expr → Ref → Bool
  mem : Ref → Expr → Expr → Bool
  trans : Expr → Expr → Bool
  equiv : Expr → Expr → Expr → Bool
  auth : Expr → Expr → Expr → Ref → Ref → Ref → Ref → Bool
  event : Expr → Ref → Bool

variable (M : Toy)

def holds : Expr → Bool
  | lawAdm i l => M.law i l
  | specPredAdm w p => M.spec w p
  | member d w s => M.mem d w s
  | transAdm x y => M.trans x y
  | equivalent a x y => M.equiv a x y
  | compAuth a x y r o hx hy => M.auth a x y r o hx hy
  | eventAdm x e => M.event x e
  | _ => false

inductive HistOf (x : Expr) : Expr → Prop
  | empty : HistOf x (histEmpty x)
  | extend {h : Expr} {e : Ref} : HistOf x h → M.event x e = true → HistOf x (histExtend h e)

/-- The value set of a closed sort. -/
def sem : Expr → Expr → Prop
  | worldS i, v => ∃ l, v = world i l ∧ M.law i l = true
  | speciesS w, v => ∃ p, v = species w p ∧ M.spec w p = true
  | manifS w s, v => ∃ d r h, v = manif w s d r h ∧ M.mem d w s = true
  | transS x y, v => ∃ r, v = transport x y r ∧ M.trans x y = true
  | histS x, v => HistOf M x v
  | witnessS p, v => ∃ r, v = witness p r ∧ holds M p = true
  | idS a t u, v => v = refl a t ∧ t = u
  | compEqS a k t u, v => v = compression a k t u ∧ M.equiv a t u = true ∧ ∃ r o hx hy, M.auth a t u r o hx hy = true
  | _, _ => False

/-- Instantiate the variables of an expression by values. -/
def inst (ρ : String → Expr) : Expr → Expr
  | var y => ρ y
  | univ i => univ i
  | worldS i => worldS i
  | world i l => world i l
  | lawAdm i l => lawAdm i l
  | speciesS w => speciesS (inst ρ w)
  | histS w => histS (inst ρ w)
  | histEmpty w => histEmpty (inst ρ w)
  | witnessS p => witnessS (inst ρ p)
  | witness p r => witness (inst ρ p) r
  | species w p => species (inst ρ w) p
  | histExtend h e => histExtend (inst ρ h) e
  | specPredAdm w p => specPredAdm (inst ρ w) p
  | eventAdm w e => eventAdm (inst ρ w) e
  | manifS w s => manifS (inst ρ w) (inst ρ s)
  | transS a b => transS (inst ρ a) (inst ρ b)
  | manif w s d r h => manif (inst ρ w) (inst ρ s) d r h
  | transport a b r => transport (inst ρ a) (inst ρ b) r
  | refl a t => refl (inst ρ a) (inst ρ t)
  | transAdm a b => transAdm (inst ρ a) (inst ρ b)
  | member d w s => member d (inst ρ w) (inst ρ s)
  | idS a s t => idS (inst ρ a) (inst ρ s) (inst ρ t)
  | compEqS a k s t => compEqS (inst ρ a) k (inst ρ s) (inst ρ t)
  | compression a k s t => compression (inst ρ a) k (inst ρ s) (inst ρ t)
  | equivalent a s t => equivalent (inst ρ a) (inst ρ s) (inst ρ t)
  | compAuth a s t r o hx hy => compAuth (inst ρ a) (inst ρ s) (inst ρ t) r o hx hy

/-- An environment satisfies a context. -/
def Sat (ρ : String → Expr) (Γ : Ctx) : Prop :=
  (∀ x a, Entry.decl x a ∈ Γ → sem M (inst ρ a) (ρ x)) ∧ (∀ r p, Entry.rcpt r p ∈ Γ → holds M (inst ρ p) = true)

variable {M} {E : Edition}

mutual

/-- K0-MOD-008: every rule of K0 is valid in the structure. -/
@[gaimua_req "GM-FML-063"]
theorem sound {Γ : Ctx} {ρ : String → Expr} (hs : Sat M ρ Γ) :
    ∀ {t a : Expr}, HasType E Γ t a → sem M (inst ρ a) (inst ρ t)
  | _, _, .var _ ha => hs.1 _ _ ha
  | _, _, .world _ _ hr => ⟨_, rfl, by simpa [inst, holds] using hs.2 _ _ hr⟩
  | _, _, .species _ hr => ⟨_, rfl, by simpa [inst, holds] using hs.2 _ _ hr⟩
  | _, _, .manif _ _ _ hr => ⟨_, _, _, rfl, by simpa [inst, holds] using hs.2 _ _ hr⟩
  | _, _, .transport _ _ hr => ⟨_, rfl, by simpa [inst, holds] using hs.2 _ _ hr⟩
  | _, _, .histEmpty _ => .empty
  | _, _, .histExtend hh hr => .extend (sound hs hh) (by simpa [inst, holds] using hs.2 _ _ hr)
  | _, _, .witness _ hr => ⟨_, rfl, hs.2 _ _ hr⟩
  | _, _, .refl _ => ⟨rfl, rfl⟩
  | _, _, .compression hce => by
    obtain ⟨h1, h2⟩ := sound_comp hs hce
    exact ⟨rfl, h1, h2⟩

theorem sound_wit {Γ : Ctx} {ρ : String → Expr} (hs : Sat M ρ Γ) :
    ∀ {t u a : Expr} {r : Ref}, WitEqJ E Γ t u a r → M.equiv (inst ρ a) (inst ρ t) (inst ρ u) = true
  | _, _, _, _, .intro _ _ hr => by simpa [inst, holds] using hs.2 _ _ hr

theorem sound_comp {Γ : Ctx} {ρ : String → Expr} (hs : Sat M ρ Γ) :
    ∀ {t u a : Expr} {k : Ref}, CompEqJ E Γ t u a k →
      M.equiv (inst ρ a) (inst ρ t) (inst ρ u) = true ∧
        ∃ r o hx hy, M.auth (inst ρ a) (inst ρ t) (inst ρ u) r o hx hy = true
  | _, _, _, _, .intro hw hk => ⟨sound_wit hs hw, _, _, _, _, by simpa [inst, holds] using hs.2 _ _ hk⟩

end

/-! ## Receipt-relative consistency -/

/-- K0 derives a witness only from a receipt in its context. -/
theorem witness_inv {Γ : Ctx} {p a : Expr} {r : Ref} (h : HasType E Γ (witness p r) a) : Entry.rcpt r p ∈ Γ := by
  cases h with
  | witness _ hr => exact hr

/-- In a context satisfied by a structure, no witness of a proposition false in the structure is derivable. -/
@[gaimua_req "GM-FML-063"]
theorem no_false_witness {Γ : Ctx} {ρ : String → Expr} (hs : Sat M ρ Γ) {p : Expr} {r : Ref}
    (hf : holds M (inst ρ p) = false) : ¬ HasType E Γ (witness p r) (witnessS p) := by
  intro h
  have := hs.2 _ _ (witness_inv h)
  rw [hf] at this
  cases this

/-- Consistency in the sense available to K0: not every well-formed proposition is witnessed in every well-formed
context. -/
def K0Consistent (E : Edition) : Prop :=
  ¬ ∀ (Γ : Ctx) (p : Expr), CtxOk E Γ → p.kind = .prop → (∀ v ∈ p.vars, v ∈ Γ.declared) →
    ∃ r, HasType E Γ (witness p r) (witnessS p)

/-- K0-META-011 as the source states it, relative to a base theory whose consistency is `BaseConsistent`. -/
def RelativeConsistency (E : Edition) (BaseConsistent : Prop) : Prop := BaseConsistent → K0Consistent E

/-- K0 is consistent in that sense outright, for every edition: in the empty context nothing is witnessed. The
statement is weak because K0 derives no proposition beyond its receipts; the substantive form is receipt-relative
(`no_false_witness`). -/
@[gaimua_req "GM-FML-063"]
theorem k0_consistent (E : Edition) : K0Consistent E := by
  intro h
  obtain ⟨r, hr⟩ := h [] (lawAdm 0 "") .empty rfl (by simp [vars])
  have := witness_inv hr
  simp at this

theorem relativeConsistency (E : Edition) (B : Prop) : RelativeConsistency E B := fun _ => k0_consistent E

/-- K0-META-012: conservativity over a source theory with sentences `σ`, provability `prov`, and a translation into
closed K0 witness judgments; stated, not claimed. -/
def Conservative (E : Edition) {σ : Type} (prov : σ → Prop) (τ : σ → Expr) (Γ₀ : Ctx) : Prop :=
  ∀ φ : σ, (∃ r, HasType E Γ₀ (witness (τ φ) r) (witnessS (τ φ))) → prov φ

/-! ## A finite nontrivial structure -/

namespace Example

open GaiMua.K0.Example

def W' : Expr := world 0 "ell2"

/-- The tables: two admitted law bundles at level 0, one species of `W`, one member, a witnessed equivalence
`W ≃ W'` at `World(0)`, one admitted event on `W`, and a transport between two manifestations. -/
def M0 : Toy where
  law i l := i == 0 && (l == "ell" || l == "ell2")
  spec w p := w == W && p == "p"
  mem d w s := d == "d" && w == W && s == S
  trans _ _ := true
  equiv a x y := a == worldS 0 && x == W && y == W'
  auth _ _ _ _ _ _ _ := false
  event x e := x == W && e == "e1"

/-- K0-MOD-001: `World(0)` is inhabited. -/
theorem world_inhabited : sem M0 (worldS 0) W := ⟨"ell", rfl, by decide⟩

/-- K0-MOD-001: universe sorts are empty (K0 has no term of a universe sort). -/
theorem univ_empty (i : Nat) (v : Expr) : ¬ sem M0 (univ i) v := by simp [sem]

/-- K0-MOD-004: the structure relates two distinct worlds by witnessed equivalence ... -/
theorem equiv_distinct : M0.equiv (worldS 0) W W' = true ∧ W ≠ W' := ⟨by decide, by decide⟩

/-- ... while their identity type is empty: equivalence does not collapse into identity. -/
theorem id_empty (v : Expr) : ¬ sem M0 (idS (worldS 0) W W') v := by
  simp only [sem, not_and]
  intro _ h
  exact absurd h (by decide)

/-- K0-MOD-005: two distinct history heads with the same subject. -/
theorem histories_distinct :
    sem M0 (histS W) (histEmpty W) ∧ sem M0 (histS W) (histExtend (histEmpty W) "e1") ∧
      histEmpty W ≠ histExtend (histEmpty W) "e1" :=
  ⟨.empty, .extend .empty (by decide), by decide⟩

/-- The worked derivation of §70.13.1 is interpreted: the manifestation lies in its sort. -/
theorem worked : sem M0 (manifS W S) m := by
  have hs : Sat M0 (fun _ => W) ([eL, eP] ++ [eM]) := by
    refine ⟨fun x a h => ?_, fun r p h => ?_⟩
    · simp [eL, eP, eM] at h
    · simp only [eL, eP, eM, List.cons_append, List.nil_append, List.mem_cons, Entry.rcpt.injEq,
        List.not_mem_nil, or_false] at h
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  exact sound (E := E1) hs checker_accepts

/-- K0-MOD-009: the formation rules admit a transport between manifestations of two different worlds; nothing
relates them in the structure beyond the admissibility table. The informal reading of transport as
structure-preserving is not enforced, and the failure is kept. -/
theorem transport_unrelated (x y : Expr) : sem M0 (transS x y) (transport x y "rT") := ⟨"rT", rfl, rfl⟩

end Example

end GaiMua.K0
