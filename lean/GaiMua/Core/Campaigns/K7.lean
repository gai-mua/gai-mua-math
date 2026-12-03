module

public import GaiMua.Req

/-!
# Campaign K7 (BUILD-SOFTWARE §10, Series 07): the conductor-11 coefficients, every prime up to the bound

The newform of level 11 is `η(q)² η(q¹¹)² = q ∏_{n ≥ 1} (1 − qⁿ)² (1 − q¹¹ⁿ)²`. Its coefficients are computed here
exactly to order `N`: the product is built factor by factor, multiplication by `1 − qᵏ` being `cₙ ↦ cₙ − cₙ₋ₖ`
(`step`). The point counts of the elliptic curve `11a1` over `𝔽_p` are the kernel's (`GaiMua.Discover.Count`, judgment
`curve_count`, on the short model `y² = x³ − 13392 x − 1080432`, valid for `p ≥ 5`); the campaign compares
`a_p = p + 1 − #E(𝔽_p)` with the coefficient of `qᵖ` at every prime `5 ≤ p ≤ N`, `p ≠ 11`. The comparison is a
verification over a declared range (status: verified), not a proof of modularity.
-/

@[expose] public section

namespace GaiMua.Campaigns.K7

/-- Multiplication by `1 − qᵏ` on a truncated series (`k ≥ 1`). -/
def step (k : Nat) (f : Array Int) : Array Int :=
  f.mapIdx fun n x => if 0 < k ∧ k ≤ n then x - f[n - k]! else x

/-- `∏_{n=1}^{N} (1 − qⁿ)² (1 − q¹¹ⁿ)²` to order `N` (coefficients of `q⁰ … q^N`). -/
def series (N : Nat) : Array Int :=
  (List.range N).foldl (fun f n =>
    let k := n + 1
    let f := step k (step k f)
    if 11 * k ≤ N then step (11 * k) (step (11 * k) f) else f) ((Array.replicate (N + 1) (0 : Int)).set! 0 1)

/-- The coefficient of `qⁿ` in `η(q)² η(q¹¹)²`, from the series to order `N` (`1 ≤ n ≤ N + 1`). -/
def coeff (N n : Nat) : Int := if n = 0 then 0 else (series N)[n - 1]!

/-- **Control**: the first coefficients, `q − 2q² − q³ + 2q⁴ + q⁵ + 2q⁶ − 2q⁷ − 2q⁹ − 2q¹⁰ + q¹¹ − 2q¹² + 4q¹³`. -/
@[gaimua_req "GM-TGD-006"]
theorem coeff_controls :
    (List.range 14).map (coeff 13) = [0, 1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, -2, 4] := by
  decide +kernel

end GaiMua.Campaigns.K7
