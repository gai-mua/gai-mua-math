import GaiMua.Research.StandardConjectures.ResidualCert
import GaiMua.Core.Base.Hilbert

/-!
# Block sites, height edges and Hermitian local signs (M5, plan v6.2 S1.2, S1.4, S1.5; layers L0, L3, L8)

* `block_site_pos` (L0 + L4) — a finite orthogonal decomposition `x = Σ_i p_i x`, with each block positive (each by
  its own expert: a unitary model, a height, a window), makes the form positive on the whole site. This is the
  checker the engine's block sites (Künneth, Lefschetz, Leray, weight, group, relation-orbit) feed.
* `height_edge_pos` (L8, source u8) — a class whose square is `−⟨φ x, φ x⟩_H` with `H` negative definite on the
  coordinates of the realization (the Néron–Tate pairing on Mordell–Weil coordinates, after the sign of the
  function-field height identity), with `φ` injective, has positive square.
* `hermitian_rank_one_sign` (L3, K6) — for a rank-one Hermitian space `a · N_{E/ℚ}` over `E = ℚ(√−D)`, the sign of
  `a` is the product of the finite Hilbert symbols `(a, −D)_p` over a good set of primes. This is the product formula
  `Base.Hilbert.product_formula`, since `(a, −D)_∞ = sign a` when `−D < 0`.
  Consequence: **rank-one Hermitian blocks over imaginary quadratic fields are decided by local data**, the base of
  the orbit window (W1, L-5).
-/

namespace GaiMua.Research.StandardConjectures.BlockSite

open Matrix

/-- **The block-site checker.** -/
theorem block_site_pos {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℚ V]
    (q : LinearMap.BilinForm ℚ V) (S : Set V) (p : ι → V → V) (hdec : ∀ x ∈ S, x = ∑ i, p i x)
    (horth : ∀ x ∈ S, ∀ i j, i ≠ j → q (p i x) (p j x) = 0)
    (hblock : ∀ x ∈ S, ∀ i, p i x ≠ 0 → 0 < q (p i x) (p i x)) : ∀ x ∈ S, x ≠ 0 → 0 < q x x := by
  intro x hx h0
  have h := FermatRankTwo.orth_pieces_pos q (fun i => p i x) (horth x hx) (hblock x hx)
    (by rw [← hdec x hx]; exact h0)
  rwa [← hdec x hx] at h

/-- Blocks given by unitary models. -/
theorem block_site_models {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℚ V]
    (q : LinearMap.BilinForm ℚ V) (S : Set V) (p : ι → V → V) (Sb : ι → Set V)
    (M : ∀ i, UnitaryModel.UModel q (Sb i)) (hdec : ∀ x ∈ S, x = ∑ i, p i x)
    (horth : ∀ x ∈ S, ∀ i j, i ≠ j → q (p i x) (p j x) = 0) (hin : ∀ x ∈ S, ∀ i, p i x ∈ Sb i) :
    ∀ x ∈ S, x ≠ 0 → 0 < q x x :=
  block_site_pos q S p hdec horth fun x hx i h => UnitaryModel.unitary_model_pos (M i) _ (hin x hx i) h

/-- **The height edge (u8).** -/
theorem height_edge_pos {V : Type*} [AddCommGroup V] [Module ℚ V] (q : LinearMap.BilinForm ℚ V) (S : Set V)
    {r : ℕ} (φ : V → Fin r → ℝ) (H : Matrix (Fin r) (Fin r) ℝ) (hH : (-H).PosDef)
    (hq : ∀ x ∈ S, ((q x x : ℚ) : ℝ) = -(φ x ⬝ᵥ (H *ᵥ φ x))) (hinj : ∀ x ∈ S, φ x = 0 → x = 0) :
    ∀ x ∈ S, x ≠ 0 → 0 < q x x := by
  intro x hx h0
  have hφ : φ x ≠ 0 := fun h => h0 (hinj x hx h)
  have h1 := hH.dotProduct_mulVec_pos hφ
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at h1
  have : (0 : ℝ) < ((q x x : ℚ) : ℝ) := by rw [hq x hx]; exact h1
  exact_mod_cast this

/-- **Rank-one Hermitian blocks over `ℚ(√−D)` are decided by local data.** -/
theorem hermitian_rank_one_sign {a D : ℤ} (ha : a ≠ 0) (hD : 0 < D) {S : Finset ℕ}
    (hS : GaiMua.Base.Hilbert.Good S a (-D)) :
    (0 < a ↔ ∏ p ∈ S, GaiMua.Attack.hilbert a (-D) p = 1) := by
  have hb : (-D : ℤ) ≠ 0 := by omega
  have hpf := GaiMua.Base.Hilbert.product_formula ha hb hS
  unfold GaiMua.Base.Hilbert.prodS GaiMua.Base.Hilbert.hInf at hpf
  have hneg : (-D : ℤ) < 0 := by omega
  have hprod : ∏ p ∈ S, GaiMua.Attack.hilbert a (-D) p = 1 ∨ ∏ p ∈ S, GaiMua.Attack.hilbert a (-D) p = -1 := by
    by_cases h : a < 0
    · rw [if_pos ⟨h, hneg⟩] at hpf
      right; linarith
    · rw [if_neg (fun h' => h h'.1)] at hpf
      left; linarith
  constructor
  · intro hpos
    rw [if_neg (fun h' => absurd h'.1 (not_lt.mpr hpos.le))] at hpf
    linarith
  · intro h1
    by_contra hle
    have hlt : a < 0 := lt_of_le_of_ne (not_lt.mp hle) ha
    rw [if_pos ⟨hlt, hneg⟩, h1] at hpf
    norm_num at hpf

/-- **Nonempty instance (G-NONVACUOUS)** of the height edge: `q = −h` on `ℚ` with `H = −1`. -/
theorem height_nonvacuous : ∀ x ∈ (Set.univ : Set ℚ), x ≠ 0 → 0 < LinearMap.mul ℚ ℚ x x :=
  height_edge_pos (LinearMap.mul ℚ ℚ) Set.univ (r := 1) (fun x _ => (x : ℝ)) (-1)
    (by rw [neg_neg]; exact Matrix.PosDef.one)
    (fun x _ => by simp [dotProduct, Matrix.mulVec, Matrix.one_apply])
    (fun x _ h => by have := congrFun h 0; simpa using this)

end GaiMua.Research.StandardConjectures.BlockSite
