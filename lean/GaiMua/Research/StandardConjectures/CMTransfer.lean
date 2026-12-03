import GaiMua.Research.StandardConjectures.CorankOne

/-!
# Totally positive transfer from CM abelian motives (M5, P5.1; layer two of the plan v5)

Let `X` be a fourfold over `F̄_p` whose primitive motive `h⁴_prim(X)` is, through an algebraic correspondence defined
over `W(F̄_p)`, a direct summand of the motive of a CM abelian variety `A` (Fermat varieties through the
Shioda–Katsura inductive structure; diagonal and Delsarte hypersurfaces; cyclic covers). Decompose into rank-one
`E`-motives over CM fields `E`, with real places `v` of `E₀`. On an algebraic class `x` of `X`, the form of `X` is
`Σ_v δ_v · z_v(x)`, where `z_v(x)` are the place-wise contributions of the form of `A` on the image of `x` and `δ ∈ E₀`
is the transfer factor (two polarizations of the same CM Hodge structure of the lift differ by a totally positive
element of `E₀`). The Hodge-type conjecture for `A` (Milne 2002, Thm 3.3, from the Hodge conjecture for CM abelian
varieties) makes every `z_v ≥ 0`, not all zero.

* `cm_transfer` — **then the form of `X` is positive on nonzero algebraic classes.**
* `tot_pos_sum` — the elementary core: a sum `Σ δ_v z_v` with `δ_v > 0`, `z_v ≥ 0`, some `z_v > 0`, is positive.
-/

namespace GaiMua.Research.StandardConjectures.CMTransfer

/-- **The elementary core.** -/
theorem tot_pos_sum {ι : Type*} [Fintype ι] (δ z : ι → ℝ) (hδ : ∀ v, 0 < δ v) (hz : ∀ v, 0 ≤ z v)
    (h : ∃ v, 0 < z v) : 0 < ∑ v, δ v * z v := by
  obtain ⟨v, hv⟩ := h
  have hnn : ∀ w ∈ Finset.univ, 0 ≤ δ w * z w := fun w _ => mul_nonneg (hδ w).le (hz w)
  exact lt_of_lt_of_le (mul_pos (hδ v) hv) (Finset.single_le_sum hnn (Finset.mem_univ v))

/-- **Totally positive transfer.** -/
theorem cm_transfer {V : Type*} [Zero V] (QX : V → ℝ) (S : Set V) (r : ℕ) (δ : Fin r → ℝ) (z : V → Fin r → ℝ)
    (hδ : ∀ v, 0 < δ v) (hrel : ∀ x ∈ S, QX x = ∑ v, δ v * z x v)
    (hz : ∀ x ∈ S, x ≠ 0 → (∀ v, 0 ≤ z x v) ∧ ∃ v, 0 < z x v) : ∀ x ∈ S, x ≠ 0 → 0 < QX x := by
  intro x hx h0
  rw [hrel x hx]
  obtain ⟨h1, h2⟩ := hz x hx h0
  exact tot_pos_sum (δ) (z x) hδ h1 h2

/-- **Nonempty instance (G-NONVACUOUS)**: one place, `δ = 1`, `z = Q = x²` on `ℝ`. -/
theorem transfer_nonvacuous : ∀ x ∈ (Set.univ : Set ℝ), x ≠ 0 → 0 < x * x :=
  cm_transfer (fun x => x * x) Set.univ 1 (fun _ => 1) (fun x _ => x * x) (fun _ => one_pos)
    (fun x _ => by simp) (fun x _ hx => ⟨fun _ => mul_self_nonneg x, ⟨0, mul_self_pos.mpr hx⟩⟩)

end GaiMua.Research.StandardConjectures.CMTransfer
