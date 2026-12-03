import GaiMua.Research.StandardConjectures.MukaiBridge
import GaiMua.Research.StandardConjectures.Kleiman

/-!
# The edge library of the world atlas (D55; `work/m5/FUSION-DESIGN.md` §1, §9)

The kernel's transport theorems in a uniform shape, so that TNRA can route over them and the kernel can check the
chains it assembles. A **property** of a world is a `Prop`; an **edge** is a theorem `premises → property`; a chain is
a composition of edges ending in literature nodes (`Lit` hypotheses). Each property carries its **logic class**
(L6): an existential (geometric) property such as B transports along any map that preserves algebraicity; a
universal one such as the positivity of a form transports only along an isometry.

* `FujikiWorld`, `HR2`, `TBlockPos` — a fourfold of `K3^[2]` type with its divisor and transcendental blocks, the
  Hodge-type property in codimension 2, and the positivity of the transcendental trace form;
* `IsoBridge`, `TTPos` — an isometric bridge to a second world and the positivity of the trace form there;
* `edge_glue` (L4) — the transcendental block positive ⇒ `HR2` (the gluing of the two blocks);
* `edge_iso` (L8, isometry) — positivity on the far side of an isometric bridge ⇒ `TBlockPos`;
* `edge_dom_B` (L8, domination) — B transported along a dominating correspondence compatible with `h` and `L`;
* `gate_counterexample` (V3) — **a non-isometric map does not transport positivity**: a world with `TTPos` on the
  far side of the identity map and `TBlockPos` false, so the L6 gate that refuses such an edge is necessary.
-/

namespace GaiMua.Research.StandardConjectures.Atlas

open Finset Matrix GaiMua.Research.StandardConjectures.Fujiki

/-- A fourfold of `K3^[2]` type as a world: the diagonal form on `H²`, the split into divisor and transcendental
classes, `L = e₀`, and the Hodge index theorem on divisors. -/
structure FujikiWorld where
  k : ℕ
  d : Fin (k + 1) → ℝ
  isT : Fin (k + 1) → Bool
  h0T : isT 0 = false
  hd0 : 0 < d 0
  hdNS : ∀ i, i ≠ 0 → isT i = false → d i < 0

/-- An algebraic class of codimension 2: symmetric, with no mixed `NS ⊗ T` part. -/
def AlgClass (W : FujikiWorld) (S : Fin (W.k + 1) → Fin (W.k + 1) → ℝ) : Prop :=
  (∀ a b, S a b = S b a) ∧ ∀ a b, W.isT a ≠ W.isT b → S a b = 0

/-- **The Hodge-type property in codimension 2** (universal: logic class ∀). -/
def HR2 (W : FujikiWorld) : Prop :=
  ∀ S, AlgClass W S → prim W.d S → (∃ a b, S a b ≠ 0) → 0 < Q W.d S

/-- **The transcendental trace form is positive on algebraic classes** (universal). -/
def TBlockPos (W : FujikiWorld) : Prop :=
  ∀ S, AlgClass W S →
    0 ≤ ∑ a, ∑ b, (if W.isT a = true ∧ W.isT b = true then W.d a * W.d b * S a b ^ 2 else 0) ∧
    ((∃ a b, W.isT a = true ∧ W.isT b = true ∧ S a b ≠ 0) →
      0 < ∑ a, ∑ b, (if W.isT a = true ∧ W.isT b = true then W.d a * W.d b * S a b ^ 2 else 0))

/-- **Edge (L4, gluing of the divisor and transcendental blocks).** -/
theorem edge_glue (W : FujikiWorld) (h : TBlockPos W) : HR2 W := by
  intro S hS hp h0
  obtain ⟨h1, h2⟩ := h S hS
  exact fujiki_hodge_full W.hd0 W.isT W.h0T W.hdNS S hS.1 hS.2 h1 h2 hp h0

/-- An isometric bridge from the transcendental block of `W` to a world with form `qS` and algebraic classes
`AlgS`, carrying algebraic classes to algebraic classes and injective on blocks. -/
structure IsoBridge (W : FujikiWorld) (n : Type) [Fintype n] [DecidableEq n] where
  θ : Matrix n (Fin (W.k + 1)) ℝ
  qS : Matrix n n ℝ
  AlgS : Matrix n n ℝ → Prop
  iso : θᵀ * qS * θ = formT W.isT W.d
  maps : ∀ S, AlgClass W S → AlgS (θ * blockT W.isT S * θᵀ)
  inj : ∀ S, AlgClass W S → θ * blockT W.isT S * θᵀ = 0 → blockT W.isT S = 0

/-- **Positivity of the trace form on the far side** (universal; for the square of a K3 surface it is the theorem of
Ito–Ito–Koshikawa, a literature node). -/
def TTPos {n : Type} [Fintype n] (qS : Matrix n n ℝ) (AlgS : Matrix n n ℝ → Prop) : Prop :=
  ∀ R', AlgS R' → R' ≠ 0 → 0 < trace (R' * qS * (R' * qS))

/-- **Edge (L8, isometric transport).** -/
theorem edge_iso (W : FujikiWorld) {n : Type} [Fintype n] [DecidableEq n] (B : IsoBridge W n)
    (h : TTPos B.qS B.AlgS) : TBlockPos W := by
  intro S hS
  have htr := trace_blockT W.isT W.d S hS.1
  have hb := GaiMua.Research.StandardConjectures.Bridge.trace_transport B.θ (formT W.isT W.d) B.qS B.iso
    (blockT W.isT S)
  refine ⟨?_, ?_⟩
  · by_cases hz : blockT W.isT S = 0
    · rw [← htr, hz]; simp
    · rw [← htr, ← hb]
      exact (h _ (B.maps S hS) (fun h' => hz (B.inj S hS h'))).le
  · rintro ⟨a, b, ha, hb', hab⟩
    have hz : blockT W.isT S ≠ 0 := by
      intro h'
      apply hab
      have := congrFun (congrFun h' a) b
      simpa [blockT, ha, hb'] using this
    rw [← htr, ← hb]
    exact h _ (B.maps S hS) (fun h' => hz (B.inj S hS h'))

/-- **Edge (L8, domination) for B** (existential: logic class ∃). -/
theorem edge_dom_B {K : Type*} [Field K] [CharZero K] (X Y : LWorld K) (Γ : X.H →ₗ[K] Y.H) (Γt : Y.H →ₗ[K] X.H)
    (hcomp : ∀ u ∈ Y.Alg, Γt ∘ₗ u ∘ₗ Γ ∈ X.Alg) (hT : IsUnit (Γt ∘ₗ Γ : Module.End K X.H))
    (hh : Γ ∘ₗ X.h = Y.h ∘ₗ Γ) (hL : Γ ∘ₗ X.L = Y.L ∘ₗ Γ) (hY : Y.B) : X.B :=
  domination_L X Y Γ Γt hcomp hT hh hL hY

/-! ## V3: the L6 gate is necessary -/

/-- The world `H² = ⟨L⟩ ⊕ T`, `T` of rank 2 with form `diag(1, −1)` (indefinite, as the transcendental part of a
projective hyperkähler fourfold is). -/
abbrev Wbad : FujikiWorld where
  k := 2
  d := ![2, 1, -1]
  isT := ![false, true, true]
  h0T := rfl
  hd0 := by norm_num
  hdNS := fun i hi hT => by fin_cases i <;> simp_all

/-- The algebraic class `e₁e₂` (off-diagonal in the transcendental block). -/
def Soff : Fin 3 → Fin 3 → ℝ := fun a b => if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1 else 0

/-- **The gate's counterexample.** On the far side of the identity map the trace form `R ↦ tr((R · 1)²) = ‖R‖²` is
positive, but the transcendental trace form of `Wbad` is negative on `e₁e₂`: positivity is not transported by a map
that is not an isometry. -/
theorem gate_counterexample :
    TTPos (1 : Matrix (Fin 3) (Fin 3) ℝ) (fun R' => R'ᵀ = R') ∧ ¬ TBlockPos Wbad := by
  refine ⟨?_, ?_⟩
  · intro R' hR' h0
    simp only [Matrix.mul_one]
    have : trace (R' * R') = ∑ i, ∑ j, R' i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have := congrFun (congrFun hR' i) j
      simp only [Matrix.transpose_apply] at this
      rw [this]
    rw [this]
    obtain ⟨i, j, hij⟩ : ∃ i j, R' i j ≠ 0 := by
      by_contra hc; push Not at hc; exact h0 (Matrix.ext hc)
    have hle : R' i j ^ 2 ≤ ∑ i, ∑ j, R' i j ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun j => R' i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun i => ∑ j, R' i j ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ i))
    have : 0 < R' i j ^ 2 := by positivity
    linarith
  · intro h
    have hS : AlgClass Wbad Soff := by
      refine ⟨fun a b => ?_, fun a b hab => ?_⟩
      · fin_cases a <;> fin_cases b <;> simp [Soff]
      · fin_cases a <;> fin_cases b <;> simp_all [Soff, Wbad]
    have := (h Soff hS).1
    simp [Wbad, Soff, Fin.sum_univ_three] at this
    norm_num at this

/-! ## The geometric bridge edge: B in degree 2 through a transcendental bridge (P2)

For a fourfold `X`, B in degree 2 asks for an algebraic `r : H⁶(X) → H²(X)` with `r ∘ L² = 1`. On the divisor part it
holds for every fourfold (the algebraic classes of `H⁶` are `L²` of those of `H²`); the content is the transcendental
part `T`. Suppose `T(X)` has a **bridge** to a world `U` (for example `T(S)` of a surface): an algebraic `φ : T → U` with
an algebraic two-sided inverse `χ`, isometric for `∫ a b L²`, so that `L²|_T = ψ ∘ φ` with `ψ = φᵗ` algebraic and
`κ = χᵗ` an algebraic left inverse of `ψ`. Then `r = χ ∘ κ` is algebraic and `r ∘ L² = 1` on `T`
(`edge_bridge_B`). The same bridge object closes the arithmetic summit (`edge_iso`): both summits meet at one edge. -/

/-- Algebraic maps between the cohomologies of worlds: a predicate closed under composition. -/
structure AlgMaps (K : Type*) [Field K] where
  alg : ∀ {A B : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B], (A →ₗ[K] B) → Prop
  comp : ∀ {A B C : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C]
    [Module K C] (f : B →ₗ[K] C) (g : A →ₗ[K] B), alg f → alg g → alg (f ∘ₗ g)

/-- **Edge (L8, bridge) for B in degree 2 on the transcendental part.** -/
theorem edge_bridge_B {K : Type*} [Field K] (M : AlgMaps K) {V U W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W] (e : V →ₗ[K] W) (φ : V →ₗ[K] U)
    (ψ : U →ₗ[K] W) (χ : U →ₗ[K] V) (κ : W →ₗ[K] U) (he : e = ψ ∘ₗ φ) (hχ : χ ∘ₗ φ = LinearMap.id)
    (hκ : κ ∘ₗ ψ = LinearMap.id) (aχ : M.alg χ) (aκ : M.alg κ) :
    ∃ r : W →ₗ[K] V, M.alg r ∧ r ∘ₗ e = LinearMap.id := by
  refine ⟨χ ∘ₗ κ, M.comp χ κ aχ aκ, ?_⟩
  rw [he]
  calc (χ ∘ₗ κ) ∘ₗ (ψ ∘ₗ φ) = χ ∘ₗ ((κ ∘ₗ ψ) ∘ₗ φ) := by simp only [LinearMap.comp_assoc]
    _ = LinearMap.id := by rw [hκ, LinearMap.id_comp, hχ]

end GaiMua.Research.StandardConjectures.Atlas
