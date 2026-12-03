module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import GaiMua.Req

/-!
# The sheaf condition on a finite cover is decidable (Chapter 12, `[GM-SIT-005]`)

A presheaf over one finite covering family is given by finite types of global and local sections, finite types of
sections on the pairwise overlaps, and the restriction maps. The sheaf condition for the family — every matching
family has exactly one amalgamation — is a proposition over finite types with decidable equality, and it is
decidable. This is the finite effective fragment of Part II: the condition is decided, not estimated.
-/

@[expose] public section

namespace GaiMua

structure FiniteCover where
  /-- index of the covering family -/
  ι : Type
  [fι : Fintype ι] [dι : DecidableEq ι]
  /-- global sections, local sections, overlap sections -/
  G : Type
  [fG : Fintype G] [dG : DecidableEq G]
  L : ι → Type
  [fL : ∀ i, Fintype (L i)] [dL : ∀ i, DecidableEq (L i)]
  V : ι → ι → Type
  [dV : ∀ i j, DecidableEq (V i j)]
  /-- restriction maps -/
  toLocal : (i : ι) → G → L i
  leftRes : (i j : ι) → L i → V i j
  rightRes : (i j : ι) → L j → V i j

attribute [instance] FiniteCover.fι FiniteCover.dι FiniteCover.fG FiniteCover.dG FiniteCover.fL
  FiniteCover.dL FiniteCover.dV

namespace FiniteCover

variable (P : FiniteCover)

/-- A family of local sections agreeing on every overlap. -/
def Matching (s : (i : P.ι) → P.L i) : Prop :=
  ∀ i j, P.leftRes i j (s i) = P.rightRes i j (s j)

/-- A global section restricting to the family. -/
def Amalgamates (g : P.G) (s : (i : P.ι) → P.L i) : Prop :=
  ∀ i, P.toLocal i g = s i

/-- The sheaf condition for the covering family. -/
def IsSheafFor : Prop :=
  ∀ s : (i : P.ι) → P.L i, P.Matching s → ∃ g, P.Amalgamates g s ∧ ∀ g', P.Amalgamates g' s → g' = g

instance (s : (i : P.ι) → P.L i) : Decidable (P.Matching s) := by
  unfold Matching; infer_instance

instance (g : P.G) (s : (i : P.ι) → P.L i) : Decidable (P.Amalgamates g s) := by
  unfold Amalgamates; infer_instance

/-- The sheaf condition on a finite cover is decidable. -/
@[gaimua_req "GM-SIT-005"]
instance decidableIsSheafFor : Decidable P.IsSheafFor := by
  unfold IsSheafFor; infer_instance

end FiniteCover
end GaiMua
