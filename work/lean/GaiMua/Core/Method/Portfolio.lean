module

public import GaiMua.Core.Method.Registry

/-!
# The portfolio of routes and the "unfillable" judgment (E7; `[GM-MCL-016]`, `[GM-MCL-017]`)

An open problem keeps several competing routes — a skeleton in a world — and each route is in one of three states:
`filled` (no role gap), `unfilled` (gaps remain) or `unfillable`. A route may be judged unfillable **only** with
no-go evidence: a theorem of the library, which the kernel checks, or a no-go result of the literature with its source
(`judge`, `unfillable_has_nogo`). Without it a route is never judged dead, however long it has stayed unfilled.

Every gap of a route says what is missing: an **object the paradigm requires** (the world has no object of the kind
the skeleton needs — a positive form, a cohomology) or an **ingredient of the proof** (the object exists, a certificate
is missing). The distinction is required (`gapKindsOk`): the two call for different moves — a world extension against
a missing object, a construction against a missing ingredient — and a route stalled on a missing object of one
paradigm is exactly where a competing paradigm may already have the object.

A portfolio is admissible when it keeps at least two live routes with different skeletons, gives every live route at
least the floor share of the budget, and spends no more than the whole budget (`portfolioOk`, `live_floor`).
-/

@[expose] public section

namespace GaiMua.Method

inductive RouteState where
  | filled
  | unfilled
  | unfillable
  deriving DecidableEq, Repr

def RouteState.tag : RouteState → String
  | .filled => "filled"
  | .unfilled => "unfilled"
  | .unfillable => "unfillable"

inductive GapKind where
  | missingParadigmObject
  | missingProofIngredient
  deriving DecidableEq, Repr

def GapKind.tag : GapKind → String
  | .missingParadigmObject => "missing_paradigm_object"
  | .missingProofIngredient => "missing_proof_ingredient"

def GapKind.ofTag? : String → Option GapKind
  | "missing_paradigm_object" => some .missingParadigmObject
  | "missing_proof_ingredient" => some .missingProofIngredient
  | _ => none

/-- No-go evidence: a library theorem (checked by the kernel) or a literature result with its source. -/
structure NoGo where
  kind : CertKind
  reference : String
  source : String
  deriving Repr

def NoGo.ok (n : NoGo) : Bool := !n.reference.isEmpty && !n.source.isEmpty && n.kind != .certificate

structure Route where
  skeleton : String
  world : String
  gaps : List (String × Option GapKind)
  noGo : Option NoGo
  share : Rat
  deriving Repr

def gapKindsOk (r : Route) : Bool := r.gaps.all fun g => g.2.isSome

abbrev PResult := Except (String × String)

def judgeFilled (r : Route) : PResult RouteState :=
  if r.gaps.isEmpty then .ok .filled else .error ("F-MCL-ROUTE-STATE-REFUSED", "the route has gaps")

def judgeUnfilled (r : Route) : PResult RouteState :=
  if r.gaps.isEmpty then .error ("F-MCL-ROUTE-STATE-REFUSED", "the route has no gap") else .ok .unfilled

def judgeUnfillable (r : Route) : PResult RouteState :=
  match r.noGo with
  | some n => if n.ok then .ok .unfillable else .error ("F-MCL-NO-GO-ABSENT", "the no-go evidence lacks its reference or its source")
  | none => .error ("F-MCL-NO-GO-ABSENT", "a route is judged unfillable only with no-go evidence")

def judgeAs (r : Route) : RouteState → PResult RouteState
  | .filled => judgeFilled r
  | .unfilled => judgeUnfilled r
  | .unfillable => judgeUnfillable r

/-- The state a route may be given (`[GM-MCL-016]`). -/
def judge (r : Route) (asked : RouteState) : PResult RouteState :=
  if gapKindsOk r then judgeAs r asked
  else .error ("F-MCL-GAP-KIND-MISSING", "every gap must say whether an object or an ingredient is missing")

theorem judge_eq (r : Route) (a : RouteState) (s : RouteState) (h : judge r a = .ok s) : judgeAs r a = .ok s := by
  unfold judge at h
  split at h
  · exact h
  · cases h

/-- **No route is judged dead without no-go evidence.** -/
@[gaimua_req "GM-MCL-016"]
theorem unfillable_has_nogo (r : Route) (s : RouteState) (h : judge r .unfillable = .ok s) :
    s = .unfillable ∧ ∃ n, r.noGo = some n ∧ n.ok = true := by
  have h' := judge_eq r _ s h
  simp only [judgeAs, judgeUnfillable] at h'
  revert h'
  cases hn : r.noGo with
  | none => intro h'; cases h'
  | some n =>
    intro h'
    simp only at h'
    by_cases hok : n.ok = true
    · simp only [hok, ite_true, Except.ok.injEq] at h'
      exact ⟨h'.symm, n, rfl, hok⟩
    · simp only [hok, Bool.false_eq_true, ite_false, reduceCtorEq] at h'

/-- A route judged `filled` has no gap. -/
theorem filled_has_no_gap (r : Route) (s : RouteState) (h : judge r .filled = .ok s) : r.gaps = [] := by
  have h' := judge_eq r _ s h
  simp only [judgeAs, judgeFilled] at h'
  by_cases he : r.gaps.isEmpty = true
  · exact List.isEmpty_iff.1 he
  · simp only [he, Bool.false_eq_true, ite_false, reduceCtorEq] at h'

def Route.live (r : Route) : Bool := r.noGo.isNone

structure Portfolio where
  problem : String
  routes : List Route
  floor : Rat
  deriving Repr

def Portfolio.live (P : Portfolio) : List Route := P.routes.filter (·.live)

/-- An admissible portfolio (`[GM-MCL-017]`). -/
def portfolioOk (P : Portfolio) : Bool :=
  decide (0 < P.floor) && P.routes.all gapKindsOk &&
    ((P.live.map (·.skeleton)).eraseDups.length ≥ 2) &&
    P.live.all (fun r => decide (P.floor ≤ r.share)) &&
    decide ((P.routes.map (·.share)).sum ≤ 1)

/-- **Every live route keeps its floor, and two skeletons stay in play.** -/
@[gaimua_req "GM-MCL-017"]
theorem live_floor (P : Portfolio) (h : portfolioOk P = true) :
    (∀ r ∈ P.live, P.floor ≤ r.share) ∧ 2 ≤ (P.live.map (·.skeleton)).eraseDups.length ∧ 0 < P.floor := by
  unfold portfolioOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hf, _⟩, h2⟩, hl⟩, _⟩ := h
  refine ⟨fun r hr => ?_, by simpa using h2, by simpa using hf⟩
  rw [List.all_eq_true] at hl
  simpa using hl r hr

end GaiMua.Method
