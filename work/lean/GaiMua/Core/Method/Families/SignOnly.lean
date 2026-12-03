module

public import GaiMua.Core.Method.Families.EffectiveModule
public import GaiMua.Core.Method.Families.PathParseval

/-!
# The sign-only bound for the lowest cohomology group (M4.5-2, items 4–6)

This is the argument of the sign-only proof of Deligne's bound (Alpöge's footnote 3, written out in Hexagon
2611.00789, §§3–6), stated over the data a cohomology theory supplies and proved from that data. Eigenvalues of
Frobenius on a group are a multiset (`EffectiveModule.tr`); a cohomology group is given by its multiset.

* `remainder_identity` (Proposition 5 there): when the Gysin maps identify the groups of a hypersurface `Y ⊂ Uᵏ`
  above the border with those of `Uᵏ` two degrees up, and at the border the source is the image plus an actual
  kernel `K`, the two alternating sums add up to `tr(lowest group of Uᵏ) + tr(K)` — a trace on an actual module;
* `Lowest` — the data of the argument for one smooth affine `U` of dimension `d` and one lisse sheaf with weights at
  most `w` over `𝔽_q`: for every `k ≥ 2`, an extension degree, the multisets of the groups of `Uᵏ` and of `Y`, the
  Gysin relations, Künneth for the lowest group (`V^{⊗k}`), the trace formula on `Uᵏ` and on `Y`, and the count
  expansion: the remainder `Q·N − Mᵏ` is a sum over at most `Q` nontrivial characters of path sums with an orthogonal
  kernel on at most `Q^d` points and weights bounded by `T₀·Q^{w/2}`;
* `lowest_bound` (Theorem 9 there): every eigenvalue of Frobenius on the lowest group has absolute value at most
  `q^{(w+d)/2}`. The proof composes `remainder_identity`, `PathParseval.path_bound` and
  `EffectiveModule.multiset_power_sum`, and lets `k → ∞`;
* `lowest_nonvacuous` (G-NONVACUOUS): the fields of `Lowest` are jointly satisfiable with `V ≠ 0`, for every `q ≥ 1`.

That étale cohomology supplies the fields of `Lowest` for an actual `U` is the content of the trace formula,
Künneth, duality, Artin vanishing, the generic weak Lefschetz theorem (Katz, ACT, Appendix A.5) and Noether
normalization: these are literature inputs, not proved here. The status of `lowest_bound` is a theorem about the
data; its reading as Deligne's bound is conditional on them.
-/

@[expose] public section

namespace GaiMua.Method.SignOnly

open Finset Filter Topology GaiMua.Method.EffectiveModule GaiMua.Method.PathParseval

theorem tr_add (s t : Multiset ℂ) (n : ℕ) : tr (s + t) n = tr s n + tr t n := by
  simp [tr, Multiset.map_add, Multiset.sum_add]

theorem tr_zero (n : ℕ) : tr 0 n = 0 := by simp [tr]

/-- The alternating sum `Σ_{i<L} (-1)^i tr(Z i)ⁿ`. -/
def alt (Z : ℕ → Multiset ℂ) (L n : ℕ) : ℂ := ∑ i ∈ range L, (-1 : ℂ) ^ i * tr (Z i) n

theorem alt_telescope (X Y : ℕ → Multiset ℂ) (K : Multiset ℂ) (hgys : ∀ a, 1 ≤ a → Y a = X (a + 1))
    (hgys0 : Y 0 = X 1 + K) (n : ℕ) :
    ∀ L, alt Y (L + 1) n + alt X (L + 1) n = tr (X 0) n + tr K n + (-1) ^ L * tr (X (L + 1)) n
  | 0 => by
    simp only [alt, zero_add, Finset.sum_range_one, pow_zero, one_mul, hgys0, tr_add]
    ring
  | L + 1 => by
    have ih := alt_telescope X Y K hgys hgys0 n L
    have e : alt Y (L + 1 + 1) n + alt X (L + 1 + 1) n =
        (alt Y (L + 1) n + alt X (L + 1) n) + (-1) ^ (L + 1) * (tr (Y (L + 1)) n + tr (X (L + 1)) n) := by
      simp only [alt, sum_range_succ]
      ring
    rw [e, ih, hgys (L + 1) (by omega)]
    ring

/-- **The remainder is a trace on an actual module** (Proposition 5 of the sign-only proof). -/
@[gaimua_req "GM-TGD-006"]
theorem remainder_identity (X Y : ℕ → Multiset ℂ) (K : Multiset ℂ) (B : ℕ) (hX : ∀ b, B < b → X b = 0)
    (hgys : ∀ a, 1 ≤ a → Y a = X (a + 1)) (hgys0 : Y 0 = X 1 + K) (n : ℕ) :
    alt Y (B + 2) n + alt X (B + 2) n = tr (X 0) n + tr K n := by
  have := alt_telescope X Y K hgys hgys0 n (B + 1)
  rw [hX (B + 1 + 1) (by omega), tr_zero, mul_zero, add_zero] at this
  exact this

/-- The data of the sign-only argument for one lowest-degree group. -/
structure Lowest where
  q : ℝ
  hq : 1 ≤ q
  w : ℝ
  d : ℕ
  /-- the eigenvalues of Frobenius on `H^d_c(U, F)` -/
  V : Multiset ℂ
  /-- for each `k`, the degree of the finite field over which the hypersurface is chosen -/
  e : ℕ → ℕ
  he : ∀ k, 1 ≤ e k
  /-- the eigenvalues of `F^{e k}` on `H^{kd+b}_c(Uᵏ)` and on `H^{kd-1+a}_c(Y)(-1)`, and the Gysin kernel -/
  X : ℕ → ℕ → Multiset ℂ
  Y : ℕ → ℕ → Multiset ℂ
  K : ℕ → Multiset ℂ
  top : ℕ → ℕ
  vanish : ∀ k b, top k < b → X k b = 0
  kunneth : ∀ k, X k 0 = tpow (V.map (· ^ e k)) k
  gysin : ∀ k a, 1 ≤ a → Y k a = X k (a + 1)
  gysin0 : ∀ k, Y k 0 = X k 1 + K k
  /-- the trace sums over `U(𝔽_{Q})` and over `Y(𝔽_{Q})`, `Q = q^{e k · n}` -/
  M : ℕ → ℕ → ℂ
  N : ℕ → ℕ → ℂ
  traceU : ∀ k n, M k n ^ k = (-1) ^ (k * d) * alt (X k) (top k + 2) n
  traceY : ∀ k n, ((q ^ (e k * n) : ℝ) : ℂ) * N k n = (-1) ^ (k * d + 1) * alt (Y k) (top k + 2) n
  /-- the count expansion: nontrivial characters, coordinate points, the orthogonal kernels, the weights -/
  Hn : ℕ → ℕ → ℕ
  hHn : ∀ k n, (Hn k n : ℝ) ≤ q ^ (e k * n)
  Npt : ℕ → ℕ → ℕ
  hNpt : ∀ k n, (Npt k n : ℝ) ≤ (q ^ (e k * n)) ^ d
  ker : ∀ k n, Fin (Hn k n) → Fin (Npt k n) → Fin (Npt k n) → ℂ
  orth : ∀ k n h, Orth (ker k n h)
  T0 : ℝ
  hT0 : 0 ≤ T0
  wt : ∀ k n, Fin (Hn k n) → ℕ → Fin (Npt k n) → ℂ
  hwt : ∀ k n h i y, ‖wt k n h i y‖ ≤ T0 * ((q ^ (e k * n) : ℝ) ^ (w / 2))
  count : ∀ k n, 2 ≤ k → 1 ≤ n →
    ((q ^ (e k * n) : ℝ) : ℂ) * N k n - M k n ^ k = ∑ h, ∑ y, path (ker k n h) (wt k n h) (k - 1) y

namespace Lowest

variable (L : Lowest)

theorem hq0 : 0 < L.q := lt_of_lt_of_le one_pos L.hq

/-- The effective module of step `k`: `V^{⊗k}` (for `F^{e k}`) plus the Gysin kernel. -/
noncomputable def W (k : ℕ) : Multiset ℂ := tpow (L.V.map (· ^ L.e k)) k + L.K k

theorem tr_W (k n : ℕ) :
    tr (L.W k) n = (-1) ^ (k * L.d + 1) * (((L.q ^ (L.e k * n) : ℝ) : ℂ) * L.N k n - L.M k n ^ k) := by
  have hid := remainder_identity (L.X k) (L.Y k) (L.K k) (L.top k) (L.vanish k) (L.gysin k) (L.gysin0 k) n
  rw [W, tr_add, ← L.kunneth k, ← hid, L.traceY, L.traceU]
  have h2 : ((-1 : ℂ) ^ (k * L.d + 1)) * (-1) ^ (k * L.d + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  linear_combination (-(alt (L.Y k) (L.top k + 2) n) - alt (L.X k) (L.top k + 2) n) * h2 +
    0 * (pow_succ (-1 : ℂ) (k * L.d))

/-- The size of one path sum, from Parseval. -/
theorem path_le (k n : ℕ) (hk : 2 ≤ k) (h : Fin (L.Hn k n)) :
    ‖∑ y, path (L.ker k n h) (L.wt k n h) (k - 1) y‖ ≤
      (L.T0 * ((L.q ^ (L.e k * n) : ℝ) ^ (L.w / 2))) ^ k * ((L.q ^ (L.e k * n)) ^ L.d) ^ (((k : ℝ) + 1) / 2) := by
  set Q : ℝ := L.q ^ (L.e k * n) with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ L.hq
  have hQd : 0 ≤ Q ^ L.d := pow_nonneg (by linarith) _
  set T := L.T0 * Q ^ (L.w / 2)
  have hT : 0 ≤ T := mul_nonneg L.hT0 (Real.rpow_nonneg (by linarith) _)
  have hb := path_bound (L.ker k n h) (L.orth k n h) (L.wt k n h) T (L.hwt k n h) (k - 1)
  rw [Fintype.card_fin, show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at hb
  have hN : ((L.Npt k n : ℝ)) ^ (k + 1) ≤ (Q ^ L.d) ^ (k + 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (L.hNpt k n) _
  have hsq : ((Q ^ L.d) ^ (((k : ℝ) + 1) / 2)) ^ 2 = (Q ^ L.d) ^ (k + 1) := by
    rw [← Real.rpow_natCast ((Q ^ L.d) ^ (((k : ℝ) + 1) / 2)) 2, ← Real.rpow_mul hQd,
      show (((k : ℝ) + 1) / 2) * ((2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hrhs : 0 ≤ T ^ k * (Q ^ L.d) ^ (((k : ℝ) + 1) / 2) := mul_nonneg (pow_nonneg hT _) (Real.rpow_nonneg hQd _)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hrhs two_ne_zero).mp ?_
  calc ‖∑ y, path (L.ker k n h) (L.wt k n h) (k - 1) y‖ ^ 2 ≤ T ^ (2 * k) * (L.Npt k n : ℝ) ^ (k + 1) := hb
    _ ≤ T ^ (2 * k) * (Q ^ L.d) ^ (k + 1) := mul_le_mul_of_nonneg_left hN (pow_nonneg hT _)
    _ = (T ^ k * (Q ^ L.d) ^ (((k : ℝ) + 1) / 2)) ^ 2 := by
      rw [mul_pow (T ^ k) _ 2, hsq]
      ring

/-- The exponent bookkeeping: `Q · (T₀ Q^{w/2})ᵏ · (Q^d)^{(k+1)/2} = T₀ᵏ · (q^{e(k a + c)})ⁿ`. -/
theorem exponent (k n : ℕ) :
    (L.q ^ (L.e k * n)) * ((L.T0 * ((L.q ^ (L.e k * n) : ℝ) ^ (L.w / 2))) ^ k *
      ((L.q ^ (L.e k * n)) ^ L.d) ^ (((k : ℝ) + 1) / 2)) =
      L.T0 ^ k * (L.q ^ ((L.e k : ℝ) * ((k : ℝ) * ((L.w + L.d) / 2) + ((L.d : ℝ) / 2 + 1)))) ^ n := by
  have hq0 := L.hq0
  set E : ℝ := (L.e k : ℝ) * n with hE
  have hQ : (L.q ^ (L.e k * n) : ℝ) = L.q ^ E := by
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  have h2 : (L.T0 * ((L.q ^ (L.e k * n) : ℝ) ^ (L.w / 2))) ^ k = L.T0 ^ k * L.q ^ (E * (L.w / 2) * k) := by
    rw [hQ, ← Real.rpow_mul hq0.le, mul_pow, ← Real.rpow_natCast (L.q ^ (E * (L.w / 2))) k,
      ← Real.rpow_mul hq0.le]
  have h3 : ((L.q ^ (L.e k * n)) ^ L.d : ℝ) ^ (((k : ℝ) + 1) / 2) = L.q ^ (E * L.d * (((k : ℝ) + 1) / 2)) := by
    rw [hQ, ← Real.rpow_natCast (L.q ^ E) L.d, ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le]
  have h4 : (L.q ^ ((L.e k : ℝ) * ((k : ℝ) * ((L.w + L.d) / 2) + ((L.d : ℝ) / 2 + 1)))) ^ n =
      L.q ^ ((L.e k : ℝ) * ((k : ℝ) * ((L.w + L.d) / 2) + ((L.d : ℝ) / 2 + 1)) * n) := by
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hq0.le]
  rw [h2, h3, h4, hQ]
  calc L.q ^ E * (L.T0 ^ k * L.q ^ (E * (L.w / 2) * k) * L.q ^ (E * L.d * (((k : ℝ) + 1) / 2)))
      = L.T0 ^ k * (L.q ^ E * L.q ^ (E * (L.w / 2) * k) * L.q ^ (E * L.d * (((k : ℝ) + 1) / 2))) := by ring
    _ = L.T0 ^ k * L.q ^ (E + E * (L.w / 2) * k + E * L.d * (((k : ℝ) + 1) / 2)) := by
        rw [Real.rpow_add hq0, Real.rpow_add hq0]
    _ = _ := by
        congr 2
        rw [hE]
        ring

/-- **The remainder bound at step `k`.** -/
theorem tr_W_le (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ‖tr (L.W k) n‖ ≤
      L.T0 ^ k * (L.q ^ ((L.e k : ℝ) * ((k : ℝ) * ((L.w + L.d) / 2) + ((L.d : ℝ) / 2 + 1)))) ^ n := by
  rw [tr_W, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, L.count k n hk hn, ← L.exponent k n]
  set P := (L.T0 * ((L.q ^ (L.e k * n) : ℝ) ^ (L.w / 2))) ^ k *
    ((L.q ^ (L.e k * n)) ^ L.d) ^ (((k : ℝ) + 1) / 2)
  have hP : 0 ≤ P := mul_nonneg (pow_nonneg (mul_nonneg L.hT0 (Real.rpow_nonneg (by
    have := one_le_pow₀ (n := L.e k * n) L.hq; linarith) _)) _) (Real.rpow_nonneg (pow_nonneg (by
    have := one_le_pow₀ (n := L.e k * n) L.hq; linarith) _) _)
  calc ‖∑ h, ∑ y, path (L.ker k n h) (L.wt k n h) (k - 1) y‖
      ≤ ∑ h, ‖∑ y, path (L.ker k n h) (L.wt k n h) (k - 1) y‖ := norm_sum_le _ _
    _ ≤ ∑ _h : Fin (L.Hn k n), P := sum_le_sum fun h _ => L.path_le k n hk h
    _ = (L.Hn k n : ℝ) * P := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ L.q ^ (L.e k * n) * P := mul_le_mul_of_nonneg_right (L.hHn k n) hP

/-- **Every eigenvalue on the lowest group has absolute value at most `q^{(w+d)/2}`.** -/
@[gaimua_req "GM-TGD-006"]
theorem lowest_bound : ∀ α ∈ L.V, ‖α‖ ≤ L.q ^ ((L.w + L.d) / 2) := by
  intro α hα
  have hq0 := L.hq0
  set a := (L.w + L.d) / 2
  set c := (L.d : ℝ) / 2 + 1
  have step : ∀ k : ℕ, 2 ≤ k → ‖α‖ ≤ L.q ^ (a + c / (k : ℝ)) := by
    intro k hk
    have hmem : (α ^ L.e k) ^ k ∈ L.W k := by
      refine Multiset.mem_add.mpr (Or.inl ?_)
      exact mem_tpow (L.V.map (· ^ L.e k)) (α ^ L.e k) (Multiset.mem_map.mpr ⟨α, hα, rfl⟩) k
    have hB : 0 ≤ L.q ^ ((L.e k : ℝ) * ((k : ℝ) * a + c)) := Real.rpow_nonneg hq0.le _
    have h := multiset_power_sum (L.W k) (L.T0 ^ k) _ hB (fun n hn => L.tr_W_le k n hk hn) _ hmem
    rw [norm_pow, norm_pow, ← pow_mul] at h
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have he0 : (0 : ℝ) < L.e k := by exact_mod_cast (show 0 < L.e k from L.he k)
    have e : L.q ^ ((L.e k : ℝ) * ((k : ℝ) * a + c)) = (L.q ^ (a + c / k)) ^ (L.e k * k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      congr 1
      push_cast
      field_simp
    rw [e] at h
    have hek : L.e k * k ≠ 0 := Nat.mul_ne_zero (by have := L.he k; omega) (by omega)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.rpow_nonneg hq0.le _) hek).mp h
  have hlim : Tendsto (fun k : ℕ => L.q ^ (a + c / k)) atTop (𝓝 (L.q ^ a)) := by
    have hc : Continuous fun t : ℝ => L.q ^ (a + t) :=
      (Real.continuous_const_rpow hq0.ne').comp (continuous_const.add continuous_id)
    have h0 : Tendsto (fun k : ℕ => c / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using (hc.tendsto 0).comp h0
  exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨2, fun k hk => step k hk⟩)

end Lowest

/-! ## A nonempty instance (G-NONVACUOUS) -/

theorem path_const (s : ℂ) (t : ℕ → Fin 1 → ℂ) (ht0 : t 0 = fun _ => s) (ht : ∀ i, 1 ≤ i → t i = fun _ => 1) :
    ∀ m, path (fun _ _ => (1 : ℂ)) t m 0 = s
  | 0 => by simp [path, ht0]
  | m + 1 => by
    have ih := path_const s t ht0 ht m
    simp [path, ht (m + 1) (by omega), ih]

theorem orth_one : Orth (fun _ _ : Fin 1 => (1 : ℂ)) := by
  intro x x'
  simp [Fin.fin_one_eq_zero x, Fin.fin_one_eq_zero x']

/-- **The fields of `Lowest` are jointly satisfiable with `V = {1} ≠ 0`**, for every `q ≥ 1` (dimension one,
weight zero; a consistency model, not a geometric `U`). -/
noncomputable def model (q : ℝ) (hq : 1 ≤ q) : Lowest where
  q := q
  hq := hq
  w := 0
  d := 1
  V := {1}
  e := fun _ => 1
  he := fun _ => le_rfl
  X := fun k b => if b = 0 then tpow (({1} : Multiset ℂ).map (· ^ 1)) k else 0
  Y := fun _ _ => 0
  K := fun _ => 0
  top := fun _ => 0
  vanish := fun k b hb => by simp [show b ≠ 0 by omega]
  kunneth := fun k => by simp
  gysin := fun k a ha => by simp
  gysin0 := fun k => by simp
  M := fun _ _ => -1
  N := fun _ _ => 0
  traceU := fun k n => by
    have h1 : tr (tpow ({1} : Multiset ℂ) k) n = 1 := by rw [tr_tpow]; simp [tr]
    simp [alt, sum_range_succ, h1, tr_zero]
  traceY := fun k n => by simp [alt, tr]
  Hn := fun _ _ => 1
  hHn := fun k n => by simpa using one_le_pow₀ (n := 1 * n) hq
  Npt := fun _ _ => 1
  hNpt := fun k n => by simpa using one_le_pow₀ (n := 1 * n) hq
  ker := fun _ _ _ => fun _ _ => 1
  orth := fun _ _ _ => orth_one
  T0 := 1
  hT0 := zero_le_one
  wt := fun k _ _ i _ => if i = 0 then (-1) ^ (k + 1) else 1
  hwt := fun k n h i y => by
    split_ifs <;> simp
  count := fun k n hk hn => by
    simp only [mul_zero, zero_sub, Fintype.sum_unique, Fin.default_eq_zero]
    rw [path_const ((-1) ^ (k + 1)) _ (by funext y; simp) (fun i hi => by funext y; simp [show i ≠ 0 by omega])]
    ring

theorem lowest_nonvacuous (q : ℝ) (hq : 1 ≤ q) : (model q hq).V ≠ 0 ∧ ∀ α ∈ (model q hq).V,
    ‖α‖ ≤ q ^ (((0 : ℝ) + (1 : ℕ)) / 2) :=
  ⟨by simp [model], (model q hq).lowest_bound⟩

/-! ## All degrees: hyperplane induction; purity by duality (§7 of the sign-only proof) -/

/-- A family of smooth affine schemes over `𝔽_q` with one lisse sheaf each, weights at most `w`: the groups vanish
below the dimension; the lowest group of every positive-dimensional member carries the data of `Lowest`; every such
member has a hyperplane section of one dimension less whose Gysin map onto the higher groups is surjective (so every
eigenvalue above the lowest degree is `q` times an eigenvalue of the section two degrees down); in dimension zero the
eigenvalues are those of the stalks. -/
structure Tower where
  q : ℝ
  hq : 1 ≤ q
  w : ℝ
  Obj : Type
  dim : Obj → ℕ
  H : Obj → ℕ → Multiset ℂ
  points : ∀ Z, dim Z = 0 → ∀ i, ∀ α ∈ H Z i, ‖α‖ ≤ q ^ ((w + i) / 2)
  below : ∀ Z i, i < dim Z → H Z i = 0
  lowest : ∀ Z, 1 ≤ dim Z → ∃ L : Lowest, L.q = q ∧ L.w = w ∧ L.d = dim Z ∧ L.V = H Z (dim Z)
  hyperplane : ∀ Z, 1 ≤ dim Z → ∃ Z', dim Z' = dim Z - 1 ∧
    ∀ i, dim Z < i → ∀ α ∈ H Z i, ∃ β ∈ H Z' (i - 2), α = q * β

/-- **Part (a): every eigenvalue on `H^i` has absolute value at most `q^{(w+i)/2}`.** -/
@[gaimua_req "GM-TGD-006"]
theorem Tower.bound (T : Tower) : ∀ d, ∀ Z, T.dim Z = d → ∀ i, ∀ α ∈ T.H Z i, ‖α‖ ≤ T.q ^ ((T.w + i) / 2) := by
  have hq0 : 0 < T.q := lt_of_lt_of_le one_pos T.hq
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro Z hZ i α hα
    rcases Nat.eq_zero_or_pos d with h0 | hd
    · exact T.points Z (hZ.trans h0) i α hα
    rcases lt_trichotomy i d with hi | hi | hi
    · rw [T.below Z i (hZ ▸ hi)] at hα
      simp at hα
    · subst hi
      obtain ⟨L, hLq, hLw, hLd, hLV⟩ := T.lowest Z (hZ ▸ hd)
      have := L.lowest_bound α (by rw [hLV, hZ]; exact hα)
      rw [hLq, hLw, hLd, hZ] at this
      exact this
    · obtain ⟨Z', hZ', hsec⟩ := T.hyperplane Z (hZ ▸ hd)
      obtain ⟨β, hβ, rfl⟩ := hsec i (hZ ▸ hi) α hα
      have hb := ih (d - 1) (by omega) Z' (by rw [hZ', hZ]) (i - 2) β hβ
      have hi2 : ((i - 2 : ℕ) : ℝ) = (i : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      rw [hi2] at hb
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      calc T.q * ‖β‖ ≤ T.q * T.q ^ ((T.w + (i - 2)) / 2) := mul_le_mul_of_nonneg_left hb hq0.le
        _ = T.q ^ (1 + (T.w + (i - 2)) / 2) := by rw [Real.rpow_add hq0, Real.rpow_one]
        _ = T.q ^ ((T.w + i) / 2) := by
          congr 1
          ring

/-- **Part (b): purity by duality.** If `α ↦ q^d / α` carries the eigenvalues on `H^i(F)` into those on
`H^{2d-i}(F^∨)`, and the dual groups satisfy part (a) with weight `-w`, every eigenvalue on `H^i(F)` has absolute
value at least `q^{(w+i)/2}`; with part (a), exactly. -/
@[gaimua_req "GM-TGD-006"]
theorem purity_of_duality (q w : ℝ) (hq : 1 ≤ q) (d i : ℕ) (hi : i ≤ 2 * d) (H H' : Multiset ℂ)
    (hdual : ∀ α ∈ H, α ≠ 0 ∧ ((q : ℂ) ^ d / α) ∈ H')
    (hbound : ∀ β ∈ H', ‖β‖ ≤ q ^ ((-w + ((2 * d - i : ℕ) : ℝ)) / 2)) :
    ∀ α ∈ H, q ^ ((w + i) / 2) ≤ ‖α‖ := by
  intro α hα
  obtain ⟨hα0, hmem⟩ := hdual α hα
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hb := hbound _ hmem
  have hn : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le, div_le_iff₀ hn] at hb
  have hcast : ((2 * d - i : ℕ) : ℝ) = 2 * d - i := by rw [Nat.cast_sub hi]; push_cast; ring
  rw [hcast] at hb
  have hsplit : q ^ (d : ℕ) = q ^ ((-w + (2 * d - i)) / 2) * q ^ ((w + i) / 2) := by
    rw [← Real.rpow_add hq0, ← Real.rpow_natCast]
    congr 1
    ring
  rw [hsplit] at hb
  have hpos : 0 < q ^ ((-w + (2 * d - i)) / 2) := Real.rpow_pos_of_pos hq0 _
  nlinarith [hpos]

/-- **The fields of `Tower` are jointly satisfiable with a member of dimension one** (a point with eigenvalue `1`,
and a curve-like member with `H¹ = {1}`, `H² = {q}`, weight zero; a consistency model). -/
noncomputable def towerModel (q : ℝ) (hq : 1 ≤ q) : Tower where
  q := q
  hq := hq
  w := 0
  Obj := Bool
  dim := fun b => if b then 1 else 0
  H := fun b i => if b then (if i = 1 then {1} else if i = 2 then {(q : ℂ)} else 0) else (if i = 0 then {1} else 0)
  points := fun Z hZ i α hα => by
    cases Z
    · simp only [Bool.false_eq_true, ite_false] at hα
      split_ifs at hα with h
      · simp only [Multiset.mem_singleton] at hα
        subst hα
        simp only [norm_one]
        exact Real.one_le_rpow hq (by subst h; norm_num)
      · simp at hα
    · simp at hZ
  below := fun Z i hi => by
    cases Z
    · simp at hi
    · simp only [ite_true] at hi ⊢
      simp [show i ≠ 1 by omega, show i ≠ 2 by omega]
  lowest := fun Z hZ => by
    cases Z
    · simp at hZ
    · exact ⟨model q hq, rfl, rfl, by simp [model], by simp [model]⟩
  hyperplane := fun Z hZ => by
    cases Z
    · simp at hZ
    · refine ⟨false, by simp, fun i hi α hα => ?_⟩
      have hi1 : i ≠ 1 := by simp only [ite_true] at hi; omega
      simp only [ite_true, hi1, ite_false] at hi hα
      split_ifs at hα with h2
      · subst h2
        simp only [Multiset.mem_singleton] at hα
        subst hα
        exact ⟨1, by simp, by ring⟩
      · simp at hα

theorem tower_nonvacuous (q : ℝ) (hq : 1 ≤ q) :
    (towerModel q hq).H true 2 ≠ 0 ∧ ∀ α ∈ (towerModel q hq).H true 2, ‖α‖ ≤ q ^ (((0 : ℝ) + (2 : ℕ)) / 2) :=
  ⟨by simp [towerModel], fun α hα => (towerModel q hq).bound 1 true rfl 2 α hα⟩

/-- **Nonempty instance of `purity_of_duality` (G-NONVACUOUS):** `d = i = 0`, `w = 0`, `H = H' = {1}`. -/
theorem purity_nonvacuous (q : ℝ) (hq : 1 ≤ q) : ∀ α ∈ ({1} : Multiset ℂ), q ^ (((0 : ℝ) + (0 : ℕ)) / 2) ≤ ‖α‖ :=
  purity_of_duality q 0 hq 0 0 le_rfl {1} {1} (fun α hα => by simp at hα; subst hα; simp)
    (fun β hβ => by simp at hβ; subst hβ; simp)

end GaiMua.Method.SignOnly
