module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import GaiMua.Core.Method.Families.AuxFunction

/-!
# Campaign K4-St: Stepanov's method for the point count of `y² = f(x)` (M2.6 delivery: the two key lemmas)

The first complete instance of the auxiliary-function skeleton (E1) at the scale of a real theorem. The target, for
`M4`: for a prime `p` and `f` of degree `m`, `|#{(x, y) : y² = f(x)} − p| ≤ C(m) √p` when `p` is large against `m`.
Stepanov's argument has three steps: an auxiliary polynomial vanishing to high order at every relevant point exists
(Siegel's lemma, linear form), a polynomial vanishing to order `ℓ` at `T` points has degree at least `ℓ T`
(vanishing), and the count follows from the degree bound. The two lemmas of the M2.6 delivery line:

* `aux_exists` — the existence step: in a space of candidate auxiliary polynomials of dimension `N`, `c < N` linear
  conditions are satisfied by a nonzero candidate (from `GaiMua.Method.AuxFunction.exists_aux`).
* `vanishing_bound` — the vanishing step: a nonzero polynomial over a field vanishing to order at least `ℓ` at every
  point of a finite set `T` satisfies `ℓ · |T| ≤ deg`.
* `stepanov_count` — together: if the conditions (vanishing to order `ℓ` on `T`) are fewer than the candidates and every
  candidate has degree at most `D`, then `ℓ |T| ≤ D`, the inequality from which Stepanov's count is read.

The construction of the specific auxiliary space (polynomials `r₀ + r₁ g` with `g = f^{(p−1)/2}`) and the proof that
the vanishing conditions are linear of the stated number are the M4 part of the campaign.
-/

@[expose] public section

open Polynomial

namespace GaiMua.Campaigns.K4St

variable {K : Type*} [Field K]

/-- **The vanishing step.** A polynomial vanishing to order at least `ℓ` at every point of `T` has degree at least
`ℓ |T|` (for the zero polynomial every multiplicity is `0`, so the hypothesis forces `ℓ = 0` or `T = ∅`). -/
@[gaimua_req "GM-MCL-028"]
theorem vanishing_bound [DecidableEq K] (P : K[X]) (T : Finset K) (ℓ : ℕ)
    (h : ∀ a ∈ T, ℓ ≤ rootMultiplicity a P) : ℓ * T.card ≤ P.natDegree := by
  classical
  have hsub : T.val.bind (fun a => Multiset.replicate ℓ a) ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro b
    rw [count_roots]
    by_cases hb : b ∈ T
    · have hn : (T.val.bind fun a => Multiset.replicate ℓ a).count b = ℓ := by
        rw [Multiset.count_bind]
        rw [Multiset.sum_map_eq_nsmul_single b]
        · simp [Multiset.count_replicate_self, Multiset.count_eq_one_of_mem T.nodup hb]
        · intro a hab _
          simp [Multiset.count_replicate, hab]
      rw [hn]
      exact h b hb
    · have : (T.val.bind fun a => Multiset.replicate ℓ a).count b = 0 := by
        rw [Multiset.count_eq_zero]
        simp only [Multiset.mem_bind, Multiset.mem_replicate, not_exists, not_and]
        intro a ha h1 h2
        exact hb (h2 ▸ ha)
      rw [this]
      exact Nat.zero_le _
  have hcard := (Multiset.card_le_card hsub).trans (card_roots' P)
  simpa [Multiset.card_bind, mul_comm] using hcard

/-- **The existence step** (Siegel's lemma, linear form): fewer linear conditions than candidates leave a nonzero
candidate satisfying all of them. -/
@[gaimua_req "GM-MCL-028"]
theorem aux_exists {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W] (ev : V →ₗ[K] W)
    (h : Module.finrank K W < Module.finrank K V) : ∃ v, v ≠ 0 ∧ ev v = 0 :=
  Method.AuxFunction.exists_aux ev h

/-- **Stepanov's inequality.** A space of candidates `ι : V →ₗ K[X]` of degree at most `D`, and the conditions "vanish to order `ℓ` at every point of `T`" expressed as a
linear map `ev` whose kernel is exactly the candidates satisfying them; if the conditions are fewer than the
candidates, then `ℓ |T| ≤ D`. -/
@[gaimua_req "GM-MCL-028"]
theorem stepanov_count [DecidableEq K] {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W] (ι : V →ₗ[K] K[X])
    (D : ℕ) (hD : ∀ v, (ι v).natDegree ≤ D) (ev : V →ₗ[K] W) (T : Finset K) (ℓ : ℕ)
    (hev : ∀ v, ev v = 0 → ∀ a ∈ T, ℓ ≤ rootMultiplicity a (ι v))
    (hdim : Module.finrank K W < Module.finrank K V) : ℓ * T.card ≤ D := by
  obtain ⟨v, _, hz⟩ := aux_exists ev hdim
  exact (vanishing_bound (ι v) T ℓ (hev v hz)).trans (hD v)

end GaiMua.Campaigns.K4St
