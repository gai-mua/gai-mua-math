module

public import GaiMua.Core.Universe.Boundary

/-!
# Problem 4: minimal extension questions, solved on finite Horn worlds

[S01, Vol. III, §24.10, pp. 8440–8441]: “MinimalExtensionQuestion turns a diagnosed deficit into an ordered search
over semantic deltas.” The problem asks, for a declared class of worlds and a declared partial order on deltas, for a
procedure that, from an independently checked obstruction, returns an extension that is minimal for the order,
consistent, conservative over the predecessor and reopens the blocked obligation.

**The class.** A world is a finite propositional Horn theory: definite rules `b₁ ∧ … ∧ bₙ → h` over atoms, and
integrity constraints (sets of atoms that may not all hold). `Derives R a` is derivability by the rules (an inductive
predicate), and the least model is computed by `cl` (`mem_cl`: `a ∈ cl R ↔ Derives R a`, with the fixpoint reached
within `|R| + 1` rounds, `cl_closed`).

**The obstruction.** An obligation `q` is blocked in `R` when `q` is not derivable. The obstruction is checked
independently by a model of `R` omitting `q`: a set of atoms closed under the rules and not containing `q`
(`checkObstruction_sound`); no search is trusted.

**Deltas and their order.** A delta is a sub-list of a declared candidate pool `P` of rules (the operators the
corpus supplies, possibly over new atoms); deltas are ordered by inclusion (`List.Sublist`), the declared partial
order; minimality is relative to that order, “not to implementation effort or textual brevity”.

**A valid delta** (`Valid`): with `R' = R ++ Δ`,
* it reopens the obligation: `Derives R' q`;
* it is consistent: no integrity constraint has all its atoms derivable in `R'`;
* it is conservative over the predecessor relative to the obligation: every atom of the predecessor's vocabulary
  derivable in `R'` is derivable in `R` with `q` added as a fact — the successor adds to the old language exactly the
  consequences of the reopened obligation, and nothing else.

**The procedure** (`minimalExtension`): enumerate the sub-lists of `P` by increasing length and return the first
valid one. **The theorems:** the returned delta is valid and minimal for inclusion (`minimalExtension_sound`); if
none is returned, no sub-list of the pool is valid (`minimalExtension_complete`). The procedure therefore solves the
problem on the class, for the declared order and pool, with the obstruction checked before the search.
-/

@[expose] public section

namespace GaiMua.Universe.MinimalExtension

abbrev Atom := Nat

structure Rule where
  body : List Atom
  head : Atom
  deriving DecidableEq, Repr

/-- Derivability by the rules. -/
inductive Derives (R : List Rule) : Atom → Prop where
  | rule (r : Rule) (hr : r ∈ R) (hb : ∀ b ∈ r.body, Derives R b) : Derives R r.head

/-! ## The least model -/

def fires (M : List Atom) (r : Rule) : Bool := r.body.all M.contains

def closedB (R : List Rule) (M : List Atom) : Bool := R.all fun r => !fires M r || M.contains r.head

def step (R : List Rule) (M : List Atom) : List Atom :=
  M ++ (R.filter fun r => fires M r && !M.contains r.head).map (·.head)

def iter (R : List Rule) : Nat → List Atom → List Atom
  | 0, M => M
  | n + 1, M => iter R n (step R M)

/-- The least model of `R`. -/
def cl (R : List Rule) : List Atom := iter R (R.length + 1) []

theorem step_fix (R : List Rule) (M : List Atom) (h : closedB R M = true) : step R M = M := by
  unfold step
  have : (R.filter fun r => fires M r && !M.contains r.head) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    have := List.all_eq_true.mp h r hr
    simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
    rcases this with h1 | h1
    · simp [h1]
    · have := List.contains_iff_mem.mp h1
      simp [this]
  rw [this]
  simp

theorem iter_fix (R : List Rule) (M : List Atom) (h : closedB R M = true) : ∀ n, iter R n M = M
  | 0 => rfl
  | n + 1 => by simp only [iter, step_fix R M h]; exact iter_fix R M h n

/-- The number of rules whose head is already in `M`; at most `|R|`. -/
def measure (R : List Rule) (M : List Atom) : Nat := (R.filter fun r => M.contains r.head).length

theorem filter_length_le {α : Type} (l : List α) (p q : α → Bool) (hpq : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => hpq x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons]
    by_cases hp : p a = true
    · simp [hp, hpq a List.mem_cons_self hp]; omega
    · by_cases hq : q a = true <;> simp [hp, hq] <;> omega

theorem filter_length_lt {α : Type} (l : List α) (p q : α → Bool) (hpq : ∀ x ∈ l, p x = true → q x = true)
    (hx : ∃ x ∈ l, q x = true ∧ p x = false) : (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.filter_cons]
    obtain ⟨x, hxl, hqx, hpx⟩ := hx
    have hle := filter_length_le l p q (fun y hy hp => hpq y (List.mem_cons_of_mem _ hy) hp)
    rcases List.mem_cons.mp hxl with rfl | hxl
    · simp only [hpx, hqx]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · have := ih (fun y hy hp => hpq y (List.mem_cons_of_mem _ hy) hp) ⟨x, hxl, hqx, hpx⟩
      by_cases hpa : p a = true
      · simp [hpa, hpq a List.mem_cons_self hpa]; omega
      · by_cases hqa : q a = true <;> simp [hpa, hqa] <;> omega

theorem step_grows (R : List Rule) (M : List Atom) (h : closedB R M = false) : measure R M < measure R (step R M) := by
  unfold measure
  apply filter_length_lt
  · intro r _ hr
    simp only [step, List.contains_iff_mem, List.mem_append] at hr ⊢
    exact .inl hr
  · simp only [closedB, List.all_eq_false, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or,
      Bool.not_eq_true] at h
    obtain ⟨r, hr, hf, hc⟩ := h
    refine ⟨r, hr, ?_, by simpa using hc⟩
    simp only [step, List.contains_iff_mem, List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true]
    exact .inr ⟨r, ⟨hr, by simpa using hf, by simpa using hc⟩, rfl⟩

theorem measure_le (R : List Rule) (M : List Atom) : measure R M ≤ R.length := List.length_filter_le _ _

theorem iter_closed (R : List Rule) : ∀ n M, measure R M + n > R.length → closedB R (iter R n M) = true
  | 0, M, h => absurd h (by have := measure_le R M; omega)
  | n + 1, M, h => by
    by_cases hc : closedB R M = true
    · rw [iter_fix R M hc]; exact hc
    · have := step_grows R M (by simpa using hc)
      exact iter_closed R n (step R M) (by omega)

/-- The least model is closed under the rules. -/
theorem cl_closed (R : List Rule) : closedB R (cl R) = true := iter_closed R _ [] (by omega)

theorem iter_sound (R : List Rule) : ∀ n M, (∀ m ∈ M, Derives R m) → ∀ a ∈ iter R n M, Derives R a
  | 0, M, hM => hM
  | n + 1, M, hM => iter_sound R n (step R M) (by
      intro a ha
      simp only [step, List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true] at ha
      rcases ha with ha | ⟨r, ⟨hr, hf, _⟩, rfl⟩
      · exact hM a ha
      · refine Derives.rule r hr fun b hb => hM b ?_
        exact List.contains_iff_mem.mp (List.all_eq_true.mp hf b hb))

theorem closed_complete (R : List Rule) (M : List Atom) (hc : closedB R M = true) (a : Atom) (h : Derives R a) :
    a ∈ M := by
  induction h with
  | rule r hr _ ih =>
    have := List.all_eq_true.mp hc r hr
    simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
    rcases this with h1 | h1
    · have : fires M r = true := List.all_eq_true.mpr fun b hb => List.contains_iff_mem.mpr (ih b hb)
      simp_all
    · exact List.contains_iff_mem.mp h1

/-- The computed least model is exactly the derivable atoms. -/
@[gaimua_req "GM-TRE-012" "GM-TRE-057"]
theorem mem_cl (R : List Rule) (a : Atom) : a ∈ cl R ↔ Derives R a :=
  ⟨iter_sound R _ [] (by simp) a, closed_complete R _ (cl_closed R) a⟩

/-! ## The obstruction, checked independently -/

/-- An obstruction to `q`: a model of `R` (closed under the rules) that omits `q`. -/
def checkObstruction (R : List Rule) (q : Atom) (model : List Atom) : Bool := closedB R model && !model.contains q

/-- A checked obstruction proves the obligation underivable. -/
@[gaimua_req "GM-TRE-057"]
theorem checkObstruction_sound (R : List Rule) (q : Atom) (M : List Atom) (h : checkObstruction R q M = true) :
    ¬ Derives R q := by
  simp only [checkObstruction, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  intro hd
  have := List.contains_iff_mem.mpr (closed_complete R M h.1 q hd)
  rw [h.2] at this
  exact Bool.noConfusion this

/-! ## Valid deltas -/

/-- A world: its rules, its integrity constraints, and the atoms of its vocabulary. -/
structure World where
  rules : List Rule
  constraints : List (List Atom)
  vocabulary : List Atom
  deriving DecidableEq, Repr

/-- The semantic conditions of §24.10 on a delta `Δ` for the obligation `q`. -/
def Valid (W : World) (q : Atom) (Δ : List Rule) : Prop :=
  Derives (W.rules ++ Δ) q ∧
    (∀ k ∈ W.constraints, ¬ ∀ b ∈ k, Derives (W.rules ++ Δ) b) ∧
    (∀ a ∈ W.vocabulary, Derives (W.rules ++ Δ) a → Derives (W.rules ++ [⟨[], q⟩]) a)

/-- The same conditions, decided on the least models. -/
def validB (W : World) (q : Atom) (Δ : List Rule) : Bool :=
  let M := cl (W.rules ++ Δ)
  let M₀ := cl (W.rules ++ [⟨[], q⟩])
  M.contains q && W.constraints.all (fun k => !k.all M.contains) &&
    W.vocabulary.all fun a => !M.contains a || M₀.contains a

theorem validB_iff (W : World) (q : Atom) (Δ : List Rule) : validB W q Δ = true ↔ Valid W q Δ := by
  have hM : ∀ R a, (cl R).contains a = true ↔ Derives R a := fun R a => by rw [List.contains_iff_mem, mem_cl]
  unfold validB Valid
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨hq, hk⟩, hc⟩
    refine ⟨(hM _ _).mp hq, fun k hk' hall => ?_, fun a ha hd => ?_⟩
    · have h1 := hk k hk'
      have h2 : k.all (cl (W.rules ++ Δ)).contains = true :=
        List.all_eq_true.mpr fun b hb => (hM _ _).mpr (hall b hb)
      rw [h2] at h1
      cases h1
    · have h1 := hc a ha
      rw [(hM _ _).mpr hd] at h1
      exact (hM _ _).mp (by simpa using h1)
  · rintro ⟨hq, hk, hc⟩
    refine ⟨⟨(hM _ _).mpr hq, fun k hk' => ?_⟩, fun a ha => ?_⟩
    · cases h2 : k.all (cl (W.rules ++ Δ)).contains with
      | false => rfl
      | true => exact absurd (fun b hb => (hM _ _).mp (List.all_eq_true.mp h2 b hb)) (hk k hk')
    · cases h3 : (cl (W.rules ++ Δ)).contains a with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_or]
        exact (hM _ _).mpr (hc a ha ((hM _ _).mp h3))

/-! ## The procedure -/

/-- All sub-lists. -/
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => subs xs ++ (subs xs).map (x :: ·)

theorem mem_subs {α : Type} : ∀ (l s : List α), s ∈ subs l ↔ s.Sublist l
  | [], s => by simp [subs]
  | x :: xs, s => by
    simp only [subs, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨t, ht, rfl⟩)
      · exact List.Sublist.cons x ((mem_subs xs s).mp h)
      · exact List.Sublist.cons_cons x ((mem_subs xs t).mp ht)
    · intro h
      cases h with
      | cons _ h => exact .inl ((mem_subs xs s).mpr h)
      | cons_cons _ h => exact .inr ⟨_, (mem_subs xs _).mpr h, rfl⟩

/-- The sub-lists of the pool, shortest first. -/
def ordered (P : List Rule) : List (List Rule) := (subs P).mergeSort fun a b => a.length ≤ b.length

theorem mem_ordered (P : List Rule) (s : List Rule) : s ∈ ordered P ↔ s.Sublist P := by
  unfold ordered
  rw [List.mem_mergeSort, mem_subs]

theorem ordered_sorted (P : List Rule) : (ordered P).Pairwise fun a b => a.length ≤ b.length := by
  have := List.pairwise_mergeSort (le := fun (a b : List Rule) => decide (a.length ≤ b.length))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (subs P)
  unfold ordered
  simpa using this

/-- In a list sorted by length, the first element satisfying `p` is preceded by no shorter element satisfying `p`. -/
theorem find_shortest {p : List Rule → Bool} : ∀ (l : List (List Rule)), l.Pairwise (fun a b => a.length ≤ b.length) →
    ∀ x, l.find? p = some x → ∀ y ∈ l, y.length < x.length → p y = false
  | [], _, _, h, _, _, _ => by simp at h
  | z :: zs, hs, x, h, y, hy, hlt => by
    rw [List.pairwise_cons] at hs
    simp only [List.find?_cons] at h
    by_cases hz : p z = true
    · simp only [hz] at h
      cases h
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · have := hs.1 y hy; omega
    · simp only [hz] at h
      rcases List.mem_cons.mp hy with rfl | hy
      · simpa using hz
      · exact find_shortest zs hs.2 x h y hy hlt

/-- The minimal extension: the first valid delta, shortest first. -/
@[gaimua_req "GM-TRE-012"]
def minimalExtension (W : World) (q : Atom) (P : List Rule) : Option (List Rule) := (ordered P).find? (validB W q)

/-- A returned delta is drawn from the pool, valid, and minimal for inclusion: every valid delta included in it is it. -/
@[gaimua_req "GM-TRE-012"]
theorem minimalExtension_sound (W : World) (q : Atom) (P Δ : List Rule) (h : minimalExtension W q P = some Δ) :
    Δ.Sublist P ∧ Valid W q Δ ∧ ∀ Δ₀, Δ₀.Sublist Δ → Valid W q Δ₀ → Δ₀ = Δ := by
  unfold minimalExtension at h
  have hm := List.mem_of_find?_eq_some h
  refine ⟨(mem_ordered P Δ).mp hm, (validB_iff W q Δ).mp (List.find?_some h), fun Δ₀ hs hv => ?_⟩
  refine Classical.byContradiction fun hne => ?_
  have hlt : Δ₀.length < Δ.length := by
    rcases Nat.lt_or_ge Δ₀.length Δ.length with h' | h'
    · exact h'
    · exact absurd (hs.eq_of_length_le h') hne
  have hmem : Δ₀ ∈ ordered P := (mem_ordered P Δ₀).mpr (hs.trans ((mem_ordered P Δ).mp hm))
  have := find_shortest (ordered P) (ordered_sorted P) Δ h Δ₀ hmem hlt
  rw [(validB_iff W q Δ₀).mpr hv] at this
  exact Bool.noConfusion this

/-- When no delta is returned, no sub-list of the pool is valid. -/
@[gaimua_req "GM-TRE-012"]
theorem minimalExtension_complete (W : World) (q : Atom) (P : List Rule) (h : minimalExtension W q P = none) :
    ∀ Δ, Δ.Sublist P → ¬ Valid W q Δ := by
  intro Δ hs hv
  unfold minimalExtension at h
  rw [List.find?_eq_none] at h
  exact h Δ ((mem_ordered P Δ).mpr hs) ((validB_iff W q Δ).mpr hv)

end GaiMua.Universe.MinimalExtension
