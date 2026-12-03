module

public import GaiMua.Core.Kernel.Obstruction

/-!
# Problem 21: the relative obstruction `∂(s_A) ∈ H¹(X, A; F)`, exactly over ℚ

On the nerve `X` of §32 (vertex stalks, edge stalks, restriction maps, coboundary `δ`), a subdomain `A` is a set of
vertex coordinates and a partial section `s_A` gives their values. Extend `s_A` by zero to `x̃`. The connecting class
`∂(s_A)` is the class of `δ x̃` modulo the coboundaries of cochains vanishing on `A`; it is zero exactly when `s_A`
extends to a global section (`δ x = 0`, `x = s_A` on `A`).

The head returns one of two certificates, each checked here:

* **zero**: an extension `x` with `δ x = 0` and `x = s_A` on `A` (`checkExtension`);
* **non-zero**: a dual vector `w` with `(δᵀ w)ᵢ = 0` for every coordinate `i` outside `A` and `⟨w, δ x̃⟩ ≠ 0`
  (`checkDual`). `relative_obstruction_sound`: then no extension exists — the class is a genuine obstruction to
  extending `s_A` ([S02, §10.1.7.3, p. 1854]).

What the class is not: an instrument. Its use as a predictor of unsupported answers requires the six reinstatement
items of [S02, §9.1.7, p. 1766] and a prospective comparison with a language model, which version 1.0.0 of the
reference implementation does not run.
-/

@[expose] public section

namespace GaiMua.Relative

open LinAlg

/-- The extension by zero of `s_A`: the value of `s_A` at the coordinates of `A`, zero elsewhere. -/
def extendByZero (n : Nat) (sA : List (Nat × Rat)) : Vec :=
  (List.range n).map fun i => (sA.lookup i).getD 0

/-- `x` agrees with `s_A` on `A`. -/
def agrees (x : Vec) (sA : List (Nat × Rat)) : Bool := sA.all fun (i, v) => x.getD i 0 == v

def checkExtension (δ : Mat) (n : Nat) (sA : List (Nat × Rat)) (x : Vec) : Bool :=
  x.length == n && isZero (mulVec δ x) && agrees x sA

def offA (sA : List (Nat × Rat)) (i : Nat) : Bool := (sA.lookup i).isNone

def checkDual (δ : Mat) (n : Nat) (sA : List (Nat × Rat)) (w : Vec) : Bool :=
  δ.all (·.length == n) && w.length == δ.length && decide (sA.map (·.1)).Nodup &&
    sA.all (·.1 < n) &&
    (List.range n).all (fun i => !offA sA i || (tmul δ w n).getD i 0 == 0) &&
    dot w (mulVec δ (extendByZero n sA)) != 0

/-! ## Lemmas on vectors indexed by position -/

theorem dot_congr_on : ∀ (u v v' : Vec), v.length = u.length → v'.length = u.length →
    (∀ i, u.getD i 0 = 0 ∨ v.getD i 0 = v'.getD i 0) → dot u v = dot u v'
  | [], _, _, _, _, _ => by simp [dot]
  | a :: u, b :: v, b' :: v', h1, h2, h => by
    simp only [dot]
    have h0 := h 0
    simp only [List.getD_cons_zero] at h0
    have ih := dot_congr_on u v v' (by simpa using h1) (by simpa using h2) (fun i => by simpa using h (i + 1))
    rw [ih]
    rcases h0 with h0 | h0
    · subst h0; grind
    · subst h0; rfl
  | _ :: _, [], _, h1, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2, _ => by simp at h2

theorem mem_of_lookup : ∀ (l : List (Nat × Rat)) (i : Nat) (v : Rat), l.lookup i = some v → (i, v) ∈ l
  | [], _, _, h => by simp at h
  | (j, w) :: l, i, v, h => by
    by_cases hj : i = j
    · subst hj; simp [List.lookup] at h; subst h; simp
    · simp [List.lookup, show (i == j) = false from by simpa using hj] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup l i v h)

theorem isZero_dot (u x : Vec) (h : isZero x = true) : dot u x = 0 := by
  rw [dot_comm]; exact dot_zero_of_isZero x u h

/-- **The class obstructs.** A checked dual certificate excludes every extension of `s_A` to a global section. -/
@[gaimua_req "GM-TOP-073"]
theorem relative_obstruction_sound (δ : Mat) (n : Nat) (sA : List (Nat × Rat)) (w : Vec)
    (hw : checkDual δ n sA w = true) : ∀ x : Vec, checkExtension δ n sA x = false := by
  intro x
  cases hx : checkExtension δ n sA x with
  | false => rfl
  | true =>
    exfalso
    simp only [checkExtension, Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨⟨hlen, hz⟩, hag⟩ := hx
    simp only [checkDual, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true', bne_iff_ne, ne_eq, List.mem_range] at hw
    obtain ⟨⟨⟨⟨⟨hrows, hwl⟩, _hnd⟩, hlt⟩, hoff⟩, hne⟩ := hw
    let xt := extendByZero n sA
    have hxt : xt.length = n := by simp [xt, extendByZero]
    have e1 : dot w (mulVec δ xt) = dot (tmul δ w n) xt := by
      rw [show n = xt.length from hxt.symm]; rw [dot_comm]
      rw [dot_comm, dot_mulVec δ w xt (fun r hr => by rw [hrows r hr, hxt]) hwl.symm]
    have e2 : dot w (mulVec δ x) = dot (tmul δ w n) x := by
      rw [dot_mulVec δ w x (fun r hr => by rw [hrows r hr, hlen]) hwl.symm, hlen]
    have e3 : dot w (mulVec δ x) = 0 := isZero_dot _ _ hz
    have htl : (tmul δ w n).length = n := length_tmul δ w n (fun r hr => hrows r hr)
    have e4 : dot (tmul δ w n) xt = dot (tmul δ w n) x := by
      apply dot_congr_on _ _ _ (by rw [hxt, htl]) (by rw [hlen, htl])
      intro i
      by_cases hi : i < n
      · cases hl : sA.lookup i with
        | none =>
          left
          rcases hoff i hi with h | h
          · simp [offA, hl] at h
          · exact h
        | some v =>
          right
          have hxv : x.getD i 0 = v := by
            have := List.all_eq_true.mp hag (i, v) (mem_of_lookup sA i v hl)
            simpa using this
          simp only [xt, extendByZero, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
            Option.map_some, Option.getD_some, hl]
          rw [← hxv, List.getD_eq_getElem?_getD]
      · left
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (tmul δ w n).length ≤ i)]
        rfl
    apply hne
    rw [e1, e4, ← e2, e3]

end GaiMua.Relative
