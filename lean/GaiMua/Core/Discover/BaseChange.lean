module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import GaiMua.Req

/-!
# L8: the Beck–Chevalley deviation and the base change that removes it (M4-3; M4-PLAN §1.3)

Transport along a square of finite sets: functions on `B` are pushed forward along `f : B → D` by summing over the
fibres, and pulled back along `g' : C → D` by composition. For a commutative square with apex `A`
(`g : A → B`, `f' : A → C`), the two routes from functions on `B` to functions on `C` are `g'^* f_*` and
`f'_* g^*`. They agree for every function exactly in the cases Beck–Chevalley describes; when they disagree, a
function and a point where the two values differ is a **certified deviation** (`deviation_sound`): the transport
along this square does not commute with restriction, and no argument may route through it.

The generation action the deviation determines is **base change**: replace the apex by the fibre product
`B ×_D C`. Over the fibre product the two routes agree for every function (`bc_fibreProduct`), which is the theorem
the action rests on. The control is the square `Bool → Unit ← Unit` with apex `Unit`, where the deviation is the
constant function `1` (`deviation_control`).
-/

@[expose] public section

namespace GaiMua.Discover

open Finset

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C] [DecidableEq D]

/-- Push forward along `f`: sum over the fibres. -/
def push {X Y : Type*} [Fintype X] [DecidableEq Y] (f : X → Y) (φ : X → ℚ) (y : Y) : ℚ :=
  ∑ x ∈ univ.filter (fun x => f x = y), φ x

/-- The two routes of a square from `B` to `C`. -/
def route₁ (f : B → D) (g' : C → D) (φ : B → ℚ) (c : C) : ℚ := push f φ (g' c)
def route₂ (g : A → B) (f' : A → C) (φ : B → ℚ) (c : C) : ℚ := push f' (φ ∘ g) c

omit [Fintype C] in
/-- **A deviation is a certificate.** A function and a point where the routes differ show that the square does not
satisfy Beck–Chevalley. -/
@[gaimua_req "GM-TGD-006"]
theorem deviation_sound (f : B → D) (g' : C → D) (g : A → B) (f' : A → C) (φ : B → ℚ) (c : C)
    (h : route₁ f g' φ c ≠ route₂ g f' φ c) : ¬ ∀ ψ c', route₁ f g' ψ c' = route₂ g f' ψ c' :=
  fun hbc => h (hbc φ c)

/-- The fibre product `B ×_D C`. -/
def FibreProduct (f : B → D) (g' : C → D) := {p : B × C // f p.1 = g' p.2}

instance (f : B → D) (g' : C → D) : Fintype (FibreProduct f g') := by unfold FibreProduct; infer_instance

/-- **Base change removes the deviation.** Over the fibre product the two routes agree for every function. -/
@[gaimua_req "GM-TGD-006"]
theorem bc_fibreProduct (f : B → D) (g' : C → D) (φ : B → ℚ) (c : C) :
    route₁ f g' φ c = route₂ (fun p : FibreProduct f g' => p.val.1) (fun p => p.val.2) φ c := by
  unfold route₁ route₂ push
  symm
  refine Finset.sum_bij (fun p _ => p.val.1) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rw [p.property, hp]
  · intro p hp q hq he
    simp only [mem_filter, mem_univ, true_and] at hp hq
    exact Subtype.ext (Prod.ext he (hp.trans hq.symm))
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    exact ⟨⟨(b, c), hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro p _
    rfl

/-- The control: `Bool → Unit ← Unit` with apex `Unit` deviates on the constant function `1`. -/
@[gaimua_req "GM-TGD-006"]
theorem deviation_control :
    route₁ (fun _ : Bool => ()) (fun _ : Unit => ()) (fun _ => (1 : ℚ)) () ≠
      route₂ (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ => (1 : ℚ)) () := by
  simp [route₁, route₂, push]

end GaiMua.Discover
