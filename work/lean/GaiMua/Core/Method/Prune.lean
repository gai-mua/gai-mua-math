module

public import GaiMua.Core.Method.Summits
public import GaiMua.Core.Method.Families.Involution
public import GaiMua.Core.Method.Families.RouteM

/-!
# Pruning a stand-in, never a route: the G-NOGO rule and the two summits rerun (M4.5-3, M4.5-8; D51, D52)

A route stalls on a gap; the engine offers stand-ins for it. A stand-in may be **pruned** only with a certified no-go:
a library theorem the kernel checks (`kind = proof`), with its source, against a role the route actually has as a gap
(`pruningOk`). The pruning removes the stand-in and leaves the route live (`PruneLedger.ok`,
`pruning_keeps_route_live`) — the rule G-NOGO. A route itself dies only as before (`GaiMua.Method.unfillable_has_nogo`).

The two summits are rerun with the routes of route M (D52) added beside the three historical paradigms, and with the
stand-ins M4.5 has certified dead:

* arithmetic summit — the trace-sign form for `positive-form` (`GaiMua.Method.Involution.nogo_trace_sign`: SG-01 and
  the countermodel `J` of SG-03), and local data in rank 4 or more for the window's `small-block`
  (`GaiMua.Base.ModFour.mod4_sharp`: finite places see `s₋` only modulo 4);
* geometric summit — the abstract Weil axioms for the `gluing` of local to global and for the `composition` of
  domination (`GaiMua.Method.Domination.nogo_axioms_alone`: the axioms do not force `Λ` to be algebraic).

Every route stays live and unfilled (`portfolios_v2_ok`).
-/

@[expose] public section

namespace GaiMua.Method

/-- A stand-in offered for a gap of a route, and the certified no-go that removed it. -/
structure Pruning where
  role : String
  candidate : String
  noGo : NoGo
  deriving Repr

/-- G-NOGO: a kernel-checked library theorem with its source, against a gap the route has. -/
def pruningOk (r : Route) (p : Pruning) : Bool :=
  p.noGo.ok && p.noGo.kind == .proof && !p.candidate.isEmpty && r.gaps.any (·.1 == p.role)

/-- A route with the stand-ins pruned from it. -/
structure PruneLedger where
  route : Route
  prunings : List Pruning
  deriving Repr

def PruneLedger.ok (L : PruneLedger) : Bool := L.route.live && L.prunings.all (pruningOk L.route)

/-- **Every pruning names a kernel-checked no-go against a gap of the route.** -/
@[gaimua_req "GM-MCL-016"]
theorem pruned_by_proof (L : PruneLedger) (h : L.ok = true) :
    ∀ p ∈ L.prunings, p.noGo.kind = .proof ∧ p.noGo.ok = true ∧ ∃ g ∈ L.route.gaps, g.1 = p.role := by
  intro p hp
  unfold PruneLedger.ok at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 p hp
  unfold pruningOk at this
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, Bool.not_eq_true'] at this
  exact ⟨this.1.1.2, this.1.1.1, this.2⟩

/-- **Pruning a stand-in keeps the route live.** -/
@[gaimua_req "GM-MCL-016"]
theorem pruning_keeps_route_live (L : PruneLedger) (h : L.ok = true) : L.route.live = true := by
  unfold PruneLedger.ok at h
  exact (Bool.and_eq_true _ _ ▸ h).1

end GaiMua.Method

namespace GaiMua.Method.Summits

open GaiMua.Method

/-! ## The routes, with route M -/

def arithPositivity : Route := ⟨"positivity.binary-form", "fourfold-char-p", [("positive-form", obj)], none, 3 / 10⟩
/-- Route M, arithmetic line: the window (`ROUTE-M.md` §2). -/
def arithWindow : Route :=
  ⟨"local.window", "fourfold-char-p", [("known-positive", ing), ("small-block", ing)], none, 1 / 4⟩
/-- Route M, arithmetic line: the polarization lift (Milne; `ROUTE-M.md` §2.3). -/
def arithLift : Route := ⟨"polarization.lift", "fourfold-char-p", [("embedding", obj), ("scaling", ing)], none, 1 / 5⟩
def arithAux : Route := ⟨"aux-function.linear", "fourfold-char-p", [("auxiliary", ing), ("vanishing", ing)], none, 1 / 8⟩
def arithAmplify : Route := ⟨"amplify.tensor-power", "fourfold-char-p", [("multiplicative-quantity", ing)], none, 1 / 8⟩

/-- Route M, geometric line: motivic domination (`ROUTE-M.md` §3). -/
def geomDomination : Route :=
  ⟨"motivic.domination", "fourfold-char-0", [("composition", obj), ("dominating-B", ing)], none, 3 / 10⟩
def geomDescent : Route := ⟨"local-global.descent", "fourfold-char-0", [("gluing", obj)], none, 1 / 4⟩
def geomAmplify : Route := ⟨"amplify.tensor-power", "fourfold-char-0", [("multiplicative-quantity", ing)], none, 1 / 5⟩
def geomPositivity : Route := ⟨"positivity.binary-form", "fourfold-char-0", [("positive-form", obj)], none, 1 / 8⟩

/-- The arithmetic summit, version 2: the three paradigms and the two arithmetic routes of route M. -/
def arithmeticV2 : Portfolio := ⟨arithmetic.problem, [arithPositivity, arithWindow, arithLift, arithAux, arithAmplify], 1 / 10⟩

/-- The geometric summit, version 2: motivic domination first, then the three paradigms. -/
def geometricV2 : Portfolio := ⟨geometric.problem, [geomDomination, geomDescent, geomAmplify, geomPositivity], 1 / 10⟩

/-! ## The stand-ins certified dead -/

def pruneLedgers : List PruneLedger := [
  ⟨arithPositivity, [⟨"positive-form", "the trace-sign form (indefinite; HODGE_SIGN SG-01)",
    ⟨.proof, "GaiMua.Method.Involution.nogo_trace_sign", "M4.5-3; the countermodel J of SG-03"⟩⟩]⟩,
  ⟨arithWindow, [⟨"small-block", "the local data alone, on a block of rank 4 or more",
    ⟨.proof, "GaiMua.Base.ModFour.mod4_sharp", "M4.5-8; ROUTE-M.md §2.1"⟩⟩]⟩,
  ⟨geomDescent, [⟨"gluing", "the abstract Weil axioms, without correspondences",
    ⟨.proof, "GaiMua.Method.Domination.nogo_axioms_alone", "M4.5-8; ROUTE-M.md §3.1"⟩⟩]⟩,
  ⟨geomDomination, [⟨"composition", "the abstract Weil axioms, without correspondences",
    ⟨.proof, "GaiMua.Method.Domination.nogo_axioms_alone", "M4.5-8; ROUTE-M.md §3.1"⟩⟩]⟩]

/-- **Both version-2 portfolios are admissible, every pruning is certified, and every route stays live.** -/
@[gaimua_req "GM-MCL-017"]
theorem portfolios_v2_ok :
    portfolioOk arithmeticV2 = true ∧ portfolioOk geometricV2 = true ∧
    arithmeticV2.live.length = 5 ∧ geometricV2.live.length = 4 ∧
    (arithmeticV2.routes ++ geometricV2.routes).all (fun r => !r.gaps.isEmpty) = true ∧
    pruneLedgers.all PruneLedger.ok = true := by
  decide +kernel

end GaiMua.Method.Summits
