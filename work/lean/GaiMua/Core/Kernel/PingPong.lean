module

public import GaiMua.Core.Kernel.LinAlg
public import GaiMua.Core.Math.Finite

/-!
# Chapter 34: the exact free witness, a projective ping-pong table over a local field (`[GM-TOP-124]`)

No separated ping-pong table exists in a compact group in the Archimedean sense, so freeness of orthogonal holonomy
is certified by an exact witness over a non-Archimedean place: the prime `p`. The witness names four letters — two
holonomy elements `a`, `b` and their inverses — and gives, for each letter `l`, an integer matrix `M_l` with
`M_l = c_l · g_l` exactly over ℚ for an integer `c_l` divisible by `p`, a start vector `v₀`, and for each letter a set
`S_l` of non-zero vectors mod `p`. The table conditions are: `M_l v₀ ∈ S_l`, and `M_l s ∈ S_l` for every `s ∈ S_h`
with `h ≠ l⁻¹` (all mod `p`).

`no_reduced_word_fixes`: under those conditions no non-empty reduced word in the four letters fixes `v₀`, so none is
the identity, and when the letters are two elements with their inverses (checked: `g ĝ = I`) the two elements generate
a free group of rank two. The argument is the classical ping-pong lemma read `p`-adically: the scaled word maps `v₀`
into the set of its first letter, never to zero mod `p`, while a word fixing `v₀` would send it to `C v₀ ≡ 0`.
-/

@[expose] public section

namespace GaiMua.PingPong

open LinAlg Finite

abbrev IVec := List Int
abbrev IMat := List (List Int)

def idot : IVec → IVec → Int
  | a :: u, b :: v => a * b + idot u v
  | _, _ => 0

def imulVec (M : IMat) (x : IVec) : IVec := M.map (idot · x)
def red (p : Int) (v : IVec) : IVec := v.map (· % p)
def castVec (v : IVec) : Vec := v.map fun (n : Int) => (n : Rat)
def castMat (M : IMat) : Mat := M.map castVec
def nonzero (v : IVec) : Bool := v.any (· != 0)

/-- The inverse letter: `0 ↔ 1`, `2 ↔ 3`. -/
def inv (l : Nat) : Nat := if l % 2 == 0 then l + 1 else l - 1

/-- A word `[l₁, …, lₙ]` is the product `g_{l₁} ⋯ g_{lₙ}`, applied right to left. -/
def apply (G : List Mat) : List Nat → Vec → Vec
  | [], x => x
  | l :: w, x => mulVec (G.getD l []) (apply G w x)

def iapply (M : List IMat) : List Nat → IVec → IVec
  | [], x => x
  | l :: w, x => imulVec (M.getD l []) (iapply M w x)

def scale (c : List Int) : List Nat → Int
  | [] => 1
  | l :: w => c.getD l 0 * scale c w

def Reduced : List Nat → Prop
  | a :: b :: w => b ≠ inv a ∧ Reduced (b :: w)
  | _ => True

structure Witness where
  p : Nat
  start : IVec
  scaled : List IMat
  factors : List Int
  sets : List (List IVec)

/-- The table conditions, decided. -/
def checkTable (G : List Mat) (W : Witness) : Bool :=
  let p : Int := W.p
  W.p ≥ 2 &&
  (List.range 4).all fun l =>
    castMat (W.scaled.getD l []) == (G.getD l []).map (smul (W.factors.getD l 0)) &&
    W.factors.getD l 0 % p == 0 &&
    (W.sets.getD l []).all (fun s => nonzero s && s == red p s) &&
    (W.sets.getD l []).contains (red p (imulVec (W.scaled.getD l []) W.start)) &&
    (List.range 4).all fun h => h == inv l || (W.sets.getD h []).all fun s =>
      (W.sets.getD l []).contains (red p (imulVec (W.scaled.getD l []) s))

/-! ## Lemmas -/

theorem idot_red (p : Int) : ∀ r u : IVec, idot r u % p = idot r (red p u) % p
  | a :: r, b :: u => by
    simp only [idot, red, List.map_cons]
    have ih := idot_red p r u
    simp only [red] at ih
    rw [Int.add_emod, ih, Int.mul_emod]
    have e : (a * (b % p) + idot r (List.map (fun x => x % p) u)) % p =
        (a % p * (b % p) % p + idot r (List.map (fun x => x % p) u) % p) % p := by
      rw [Int.add_emod, Int.mul_emod, Int.emod_emod_of_dvd b (Int.dvd_refl p)]
    exact e.symm
  | [], _ => by simp [idot]
  | _ :: _, [] => by simp [idot, red]

theorem red_imulVec (p : Int) (M : IMat) (u : IVec) : red p (imulVec M u) = red p (imulVec M (red p u)) := by
  simp only [red, imulVec, List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply]
  exact idot_red p r u

theorem cast_idot : ∀ r u : IVec, ((idot r u : Int) : Rat) = dot (castVec r) (castVec u)
  | a :: r, b :: u => by
    simp only [idot, castVec, List.map_cons, dot]
    have := cast_idot r u
    simp only [castVec] at this
    rw [Rat.intCast_add, Rat.intCast_mul, this]
  | [], _ => by simp [idot, castVec, dot]
  | _ :: _, [] => by simp [idot, castVec, dot]

theorem cast_imulVec (M : IMat) (u : IVec) : castVec (imulVec M u) = mulVec (castMat M) (castVec u) := by
  simp only [castVec, imulVec, castMat, mulVec, List.map_map]
  apply List.map_congr_left
  intro r _
  exact cast_idot r u

theorem dot_smul_right (c : Rat) (r y : Vec) : dot r (smul c y) = c * dot r y := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem mulVec_smul_mat (c : Rat) (A : Mat) (y : Vec) : mulVec (A.map (smul c)) y = smul c (mulVec A y) := by
  simp only [mulVec, smul, List.map_map]
  apply List.map_congr_left
  intro r _
  exact dot_smul_left c r y

theorem mulVec_smul_vec (c : Rat) (A : Mat) (y : Vec) : mulVec A (smul c y) = smul c (mulVec A y) := by
  simp only [mulVec, smul, List.map_map]
  apply List.map_congr_left
  intro r _
  exact dot_smul_right c r y

theorem smul_smul (a b : Rat) (v : Vec) : smul a (smul b v) = smul (a * b) v := by
  simp only [smul, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply]
  rw [Rat.mul_assoc]

/-! ## The argument -/

/-- The scaled word is the scale times the word. -/
theorem cast_iapply (G : List Mat) (W : Witness) (hc : checkTable G W = true) :
    ∀ w : List Nat, (∀ l ∈ w, l < 4) →
      castVec (iapply W.scaled w W.start) = smul (scale W.factors w : Rat) (apply G w (castVec W.start))
  | [], _ => by
    simp only [iapply, apply, scale, castVec, smul, List.map_map]
    apply List.ext_getElem (by simp)
    intro i _ _
    simp
  | l :: w, hl => by
    have hl4 : l < 4 := hl l (by simp)
    simp only [checkTable, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
    have hM := (hc.2 l hl4).1.1.1.1
    simp only [iapply, apply, scale]
    rw [cast_imulVec, hM, cast_iapply G W (by
        simp only [checkTable, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]; exact hc) w
        (fun l' h' => hl l' (by simp [h'])),
      mulVec_smul_mat, mulVec_smul_vec, smul_smul, Rat.intCast_mul]

/-- The scaled image of `v₀` under a non-empty reduced word lies, mod `p`, in the set of its first letter. -/
theorem iapply_mem (G : List Mat) (W : Witness) (hc : checkTable G W = true) :
    ∀ (l : Nat) (w : List Nat), (∀ x ∈ l :: w, x < 4) → Reduced (l :: w) →
      (W.sets.getD l []).contains (red W.p (iapply W.scaled (l :: w) W.start)) = true
  | l, [], hl, _ => by
    simp only [checkTable, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
    exact (hc.2 l (hl l (by simp))).1.2
  | l, h :: w, hl, hr => by
    have hc' := hc
    simp only [checkTable, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      beq_iff_eq] at hc'
    have ih := iapply_mem G W hc h w (fun x hx => hl x (by simp [hx])) hr.2
    have step := (hc'.2 l (hl l (by simp))).2 h (hl h (by simp))
    rcases step with e | step
    · exact absurd e hr.1
    · have hmem := List.contains_iff_mem.mp ih
      have := step _ hmem
      simp only [iapply] at this ⊢
      rw [red_imulVec]
      exact this

theorem red_scaled_zero (p : Int) (C : Int) (hC : C % p = 0) (v : IVec) :
    nonzero (red p (v.map (C * ·))) = false := by
  simp only [nonzero, red, List.map_map, List.any_eq_false, List.mem_map, Function.comp_apply, bne_iff_ne,
    ne_eq, Decidable.not_not, forall_exists_index, and_imp]
  intro x y _ e
  rw [← e, Int.mul_emod, hC, Int.zero_mul, Int.zero_emod]

theorem castVec_inj : ∀ u v : IVec, castVec u = castVec v → u = v
  | [], [], _ => rfl
  | a :: u, b :: v, h => by
    simp only [castVec, List.map_cons, List.cons.injEq] at h
    rw [Rat.intCast_inj.mp h.1, castVec_inj u v h.2]
  | [], _ :: _, h => by simp [castVec] at h
  | _ :: _, [], h => by simp [castVec] at h

/-- **No non-empty reduced word fixes the start vector.** Hence no such word is the identity, and when the four
letters are two elements and their inverses, the two elements generate a free group of rank two. -/
@[gaimua_req "GM-TOP-124" "GM-TOP-120"]
theorem no_reduced_word_fixes (G : List Mat) (W : Witness) (hc : checkTable G W = true)
    (w : List Nat) (hw : w ≠ []) (hl : ∀ l ∈ w, l < 4) (hr : Reduced w) :
    apply G w (castVec W.start) ≠ castVec W.start := by
  intro hfix
  obtain ⟨l, w', rfl⟩ := List.exists_cons_of_ne_nil hw
  have hcast := cast_iapply G W hc (l :: w') hl
  rw [hfix] at hcast
  have hsc : smul (scale W.factors (l :: w') : Rat) (castVec W.start) =
      castVec (W.start.map (scale W.factors (l :: w') * ·)) := by
    simp only [smul, castVec, List.map_map]
    apply List.map_congr_left
    intro x _
    simp [Rat.intCast_mul]
  rw [hsc] at hcast
  have heq := castVec_inj _ _ hcast
  have hmem := iapply_mem G W hc l w' hl hr
  rw [heq] at hmem
  have hC : scale W.factors (l :: w') % (W.p : Int) = 0 := by
    simp only [checkTable, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
    have h0 := (hc.2 l (hl l (by simp))).1.1.1.2
    show (W.factors.getD l 0 * scale W.factors w') % (W.p : Int) = 0
    rw [Int.mul_emod, h0, Int.zero_mul, Int.zero_emod]
  have hz := red_scaled_zero W.p _ hC W.start
  simp only [checkTable, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have hnz := (hc.2 l (hl l (by simp))).1.1.2 _ (List.contains_iff_mem.mp hmem)
  rw [hz] at hnz
  exact Bool.false_ne_true hnz.1

/-! ## The admission of a free verdict -/

def mmul (A B : Mat) : Mat := A.map fun r => (List.range ((B.head?.map List.length).getD 0)).map fun j =>
  dot r (B.map (·.getD j 0))

def eye (d : Nat) : Mat := (List.range d).map fun i => (List.range d).map fun j => if i == j then 1 else 0

/-- The four letters are two elements and their inverses: `g₀ g₁ = I = g₁ g₀`, `g₂ g₃ = I = g₃ g₂`. -/
def inversePairs (G : List Mat) (d : Nat) : Bool :=
  G.length == 4 && G.all (fun A => A.length == d && A.all (·.length == d)) &&
  [(0, 1), (2, 3)].all fun (i, j) =>
    mmul (G.getD i []) (G.getD j []) == eye d && mmul (G.getD j []) (G.getD i []) == eye d

/-- `[GM-TOP-124]`: a free verdict is admitted only on a verified exact witness of the declared list over an exact
record; a numerical ping-pong table in a compact group is refused. Returns whether the witness certifies. -/
@[gaimua_req "GM-TOP-124" "GM-TOP-123"]
def certifyFree (kind : String) (G : List Mat) (d : Nat) (W : Witness) : R Bool := do
  need (kind != "NumericalPingPong" && kind != "CoveringCount" && kind != "CollisionCount") "F-HOL-NUMERICAL-PINGPONG"
    "no separated ping-pong table exists in a compact group in the Archimedean sense, and a count certifies nothing; the witness is exact or the verdict is undetermined"
  pure (kind == "LocalFieldProjective" && d ≥ 3 && inversePairs G d && checkTable G W)

/-- **A certified free verdict rests on the checked table.** -/
@[gaimua_req "GM-TOP-124"]
theorem certifyFree_sound (kind : String) (G : List Mat) (d : Nat) (W : Witness)
    (h : certifyFree kind G d W = .ok true) :
    inversePairs G d = true ∧ ∀ w : List Nat, w ≠ [] → (∀ l ∈ w, l < 4) → Reduced w →
      apply G w (castVec W.start) ≠ castVec W.start := by
  unfold certifyFree at h
  obtain ⟨-, h⟩ := need_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.2, fun w hw hl hr => no_reduced_word_fixes G W h.2 w hw hl hr⟩

end GaiMua.PingPong
