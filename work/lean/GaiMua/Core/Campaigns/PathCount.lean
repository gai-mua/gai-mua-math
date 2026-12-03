module

public import GaiMua.Core.Universe.Boundary

/-!
# The zeros of the path quadric, counted by a proved dynamic programme (M4-8, rung R-8)

`pathVal (x₀ :: x₁ :: … :: xₖ) = x₀x₁ + x₁x₂ + … + x_{k−1}xₖ`. For a list `A` of residues below `q`, the number of
zeros of the path quadric in `Aⁿ` modulo `q` is the number of lists `x :: l`, `x ∈ A`, `l ∈ A^{n−1}`, with
`pathVal (x :: l) ≡ 0`. Enumerating `Aⁿ` is exponential; the dynamic programme is not:

* `P n x v` — the number of `l ∈ Aⁿ` with `pathVal (x :: l) % q = v`, by the recursion of the first step
  (`P (n+1) x v = Σ_{b ∈ A} Σ_{w < q} [(x b + w) % q = v] P n b w`); `P_spec` proves it equals the enumeration.
* `table n` — the values of `P n` on `[0, q)²`, layer by layer in arrays (`table_eq`).
* `zeros A q n = Σ_{x ∈ A} P (n − 1) x 0` — the count; `zeros_spec` states it as the enumeration of `Aⁿ`.

The judgment `path_count` of the kernel evaluates `table` and returns `zeros`, so every count the engine mines is the
kernel's, and `zeros_spec` says what it counts. Nothing here imports Mathlib.
-/

@[expose] public section

namespace GaiMua.Campaigns.PathCount

/-- `x₀x₁ + x₁x₂ + …` over consecutive pairs. -/
def pathVal : List Nat → Nat
  | a :: b :: r => a * b + pathVal (b :: r)
  | _ => 0

/-- All lists of length `n` over `A`. -/
def lists (A : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => A.flatMap fun b => (lists A n).map (b :: ·)

/-- The enumeration: lists `l` of length `n` over `A` with `pathVal (x :: l) % q = v`. -/
def spec (A : List Nat) (q n x v : Nat) : Nat := ((lists A n).filter fun l => pathVal (x :: l) % q == v).length

/-- One step of the recursion on the first variable. -/
def step (A : List Nat) (q : Nat) (prev : Nat → Nat → Nat) (x v : Nat) : Nat :=
  (A.map fun b => ((List.range q).map fun w => if (x * b + w) % q == v then prev b w else 0).sum).sum

def P (A : List Nat) (q : Nat) : Nat → Nat → Nat → Nat
  | 0 => fun _ v => if 0 % q == v then 1 else 0
  | n + 1 => step A q (P A q n)

theorem sum_map_zero {α : Type} (l : List α) (f : α → Nat) (h : ∀ w ∈ l, f w = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih fun w hw => h w (by simp [hw])]

theorem sum_map_add' {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun w => f w + g w).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]; omega

/-- A sum over the residues below `q` of a term supported at one residue `c < q`. -/
theorem sum_range_single (q c : Nat) (hc : c < q) (h : Nat → Nat) :
    ((List.range q).map fun w => if c == w then h w else 0).sum = h c := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases hcq : c < q
    · rw [ih hcq]
      have : c ≠ q := by omega
      simp [this]
    · have hcq' : c = q := by omega
      subst hcq'
      rw [sum_map_zero _ _ (fun w hw => by
        have : w < c := List.mem_range.mp hw
        have : c ≠ w := by omega
        simp [this])]
      simp

/-- Grouping a count by the residue of a value: each element is counted at exactly one residue below `q`. -/
theorem group_by_residue {α : Type} (L : List α) (f : α → Nat) (g : Nat → Bool) (q : Nat) (hq : 0 < q) :
    (L.filter fun l => g (f l % q)).length =
      ((List.range q).map fun w => if g w then (L.filter fun l => f l % q == w).length else 0).sum := by
  induction L with
  | nil => exact (sum_map_zero _ _ fun w _ => by simp).symm
  | cons a L ih =>
    have hlt : f a % q < q := Nat.mod_lt _ hq
    have hpt : ∀ w, (if g w then ((a :: L).filter fun l => f l % q == w).length else 0) =
        (if g w then (L.filter fun l => f l % q == w).length else 0) +
          (if f a % q == w then (if g w then 1 else 0) else 0) := by
      intro w
      by_cases hw : f a % q = w <;> by_cases hgw : g w = true <;> simp [hw, hgw]
    rw [List.map_congr_left (fun w _ => hpt w), sum_map_add', ← ih,
      sum_range_single q (f a % q) hlt (fun w => if g w then 1 else 0)]
    by_cases hg : g (f a % q) = true
    · simp [hg]
    · simp [hg]

theorem lists_succ (A : List Nat) (n : Nat) : lists A (n + 1) = A.flatMap fun b => (lists A n).map (b :: ·) := rfl

theorem length_filter_flatMap {α β : Type} (L : List α) (F : α → List β) (p : β → Bool) :
    ((L.flatMap F).filter p).length = (L.map fun a => ((F a).filter p).length).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.filter_append, ih]

/-- **The recursion is the enumeration.** -/
@[gaimua_req "GM-TGD-009"]
theorem P_spec (A : List Nat) (q : Nat) (hq : 0 < q) : ∀ n x v, v < q → P A q n x v = spec A q n x v := by
  intro n
  induction n with
  | zero =>
    intro x v _
    have hp : pathVal [x] % q = 0 := by simp [pathVal]
    by_cases h : 0 = v
    · subst h; simp [P, spec, lists, List.filter, hp]
    · have h' : (0 == v) = false := by simp [h]
      simp [P, spec, lists, List.filter, hp, h']
  | succ n ih =>
    intro x v hv
    simp only [P, step, spec, lists_succ, length_filter_flatMap]
    congr 1
    apply List.map_congr_left
    intro b _
    rw [List.filter_map, List.length_map]
    have hfun : ((fun l => pathVal (x :: l) % q == v) ∘ (b :: ·)) =
        fun l => (fun r => (x * b + r) % q == v) (pathVal (b :: l) % q) := by
      funext l
      simp [Function.comp, pathVal, Nat.add_mod]
    rw [hfun, group_by_residue (lists A n) (fun l => pathVal (b :: l)) (fun r => (x * b + r) % q == v) q hq]
    apply congrArg
    apply List.map_congr_left
    intro w hw
    have hw' : w < q := List.mem_range.mp hw
    by_cases hc : (x * b + w) % q = v
    · simp [hc, ih b w hw', spec]
    · simp [hc]

/-! ## The layered tables -/

def lookup (T : Array (Array Nat)) (x v : Nat) : Nat := (T.getD x #[]).getD v 0

def tableOf (q : Nat) (f : Nat → Nat → Nat) : Array (Array Nat) :=
  Array.ofFn (n := q) fun x => Array.ofFn (n := q) fun v => f x.val v.val

theorem lookup_tableOf (q : Nat) (f : Nat → Nat → Nat) {x v : Nat} (hx : x < q) (hv : v < q) :
    lookup (tableOf q f) x v = f x v := by
  simp [lookup, tableOf, Array.getD, hx, hv]

/-- The tables, layer by layer. -/
def table (A : List Nat) (q : Nat) : Nat → Array (Array Nat)
  | 0 => tableOf q (P A q 0)
  | n + 1 => tableOf q (step A q (lookup (table A q n)))

theorem step_congr (A : List Nat) (q : Nat) (hA : ∀ b ∈ A, b < q) (f g : Nat → Nat → Nat)
    (h : ∀ b w, b < q → w < q → f b w = g b w) (x v : Nat) : step A q f x v = step A q g x v := by
  simp only [step]
  congr 1
  apply List.map_congr_left
  intro b hb
  congr 1
  apply List.map_congr_left
  intro w hw
  rw [h b w (hA b hb) (List.mem_range.mp hw)]

/-- **The tables are the recursion.** -/
@[gaimua_req "GM-TGD-009"]
theorem table_eq (A : List Nat) (q : Nat) (hA : ∀ b ∈ A, b < q) :
    ∀ n x v, x < q → v < q → lookup (table A q n) x v = P A q n x v := by
  intro n
  induction n with
  | zero => intro x v hx hv; exact lookup_tableOf q _ hx hv
  | succ n ih =>
    intro x v hx hv
    simp only [table]
    rw [lookup_tableOf q _ hx hv]
    exact step_congr A q hA _ _ ih x v

/-- The number of zeros of the path quadric in `Aⁿ` (`n ≥ 1`), read from the tables. -/
def zeros (A : List Nat) (q n : Nat) : Nat := (A.map fun x => lookup (table A q (n - 1)) x 0).sum

/-- **What the kernel counts.** For `n ≥ 1`, `zeros A q n` is the number of `x :: l` with `x ∈ A`, `l ∈ A^{n−1}` and
`pathVal (x :: l) ≡ 0 (mod q)`. -/
@[gaimua_req "GM-TGD-009"]
theorem zeros_spec (A : List Nat) (q n : Nat) (hq : 0 < q) (hA : ∀ b ∈ A, b < q) :
    zeros A q n = (A.map fun x => ((lists A (n - 1)).filter fun l => pathVal (x :: l) % q == 0).length).sum := by
  simp only [zeros]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [table_eq A q hA _ x 0 (hA x hx) hq, P_spec A q hq _ x 0 hq]
  rfl

/-- The quadratic residues of `𝔽_q`: the nonzero squares, as residues below `q`. -/
def residues (q : Nat) : List Nat := ((List.range q).filter fun x => x != 0 && (List.range q).any fun y => y * y % q == x)

/-- Controls: the counts of the K4-S ledger for the residues, `q = 5` and `q = 13`, by the tables and by the
enumeration. -/
theorem controls :
    residues 5 = [1, 4] ∧ zeros (residues 5) 5 2 = 0 ∧ zeros (residues 5) 5 3 = 4 ∧
    zeros (residues 13) 13 3 = 36 ∧
    zeros (residues 5) 5 3 = ((residues 5).map fun x =>
      ((lists (residues 5) 2).filter fun l => pathVal (x :: l) % 5 == 0).length).sum := by
  decide +kernel

end GaiMua.Campaigns.PathCount
