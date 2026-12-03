module

public import GaiMua.Core.Universe.Boundary

/-!
# Chapter 28: the tower's order, its degenerations, its two kinds of data, its channels

* **Order** (`[GM-TOP-003]`). The forced part of the order is the type dependency of §28.1: layer `a` precedes layer
  `b` when `a`'s output appears in `b`'s input type (`forced`). An evaluation order is accepted when it lists the nine
  layers once and respects every forced pair (`checkOrder`, `checkOrder_sound`); a transposition of two free layers is
  accepted (`Example.free_transposed`), of two forced layers refused (`Example.forced_transposed`).
* **Degeneration** (`[GM-TOP-006]`). Degeneration is per module; there is no single switch (`degenerate`).
* **Value and structure** (`[GM-TOP-007]`). A kernel result is stored under its structure-carrying data — site, cover,
  nerve, restriction maps, coefficient system — and never under its values (`Store`); a query by values that matches
  results with different structures is refused (`queryByValues`). Two results with different structures are different
  entries of the store (`insert_distinct`).
* **Channels** (`[GM-TOP-206]`). The index, section and certificate channels are typed apart (`Channel`); a
  certificate never feeds a primary loss; each layer carries the runtime check of §28.3 and a disabled check fails the
  run; the checks a caller receives are a function of the layer alone (`checksFor`), so TNRA and GDRA receive the same
  (`checks_caller_independent`).
-/

@[expose] public section

namespace GaiMua.Kernel.Tower

open Check Identity Universe

def layers : List String := ["L0", "L1", "L2", "L3", "L4", "L5", "L6", "L7", "L8"]

/-- The type dependency of §28.1: the output of the first appears in the input type of the second. -/
def forced : List (String × String) :=
  [("L0", "L1"), ("L1", "L2"), ("L2", "L3"), ("L3", "L4"), ("L1", "L4"), ("L4", "L5"), ("L4", "L6"), ("L0", "L7"),
   ("L1", "L7"), ("L0", "L8")]

def indexIn (order : List String) (l : String) : Nat := order.idxOf l

/-- `[GM-TOP-003]`. -/
@[gaimua_req "GM-TOP-003"]
def checkOrder (order : List String) : J Unit := do
  req (order.length == 9 && layers.all order.contains) "F-KRN-ORDER-VIOLATED" "order" "the order lists the nine layers once"
  match forced.find? fun (a, b) => !(decide (indexIn order a < indexIn order b)) with
  | some (a, b) => refuse "F-KRN-ORDER-VIOLATED" "order" s!"{a} precedes {b}: the output of {a} appears in the input type of {b}"
  | none => pure ()

@[gaimua_req "GM-TOP-003"]
theorem checkOrder_sound {o : List String} (h : checkOrder o = .ok ()) :
    ∀ p ∈ forced, indexIn o p.1 < indexIn o p.2 := by
  unfold checkOrder at h
  obtain ⟨_, h⟩ := req_bind_ok h
  split at h
  · simp [refuse] at h
  · rename_i hn
    intro p hp
    have := List.find?_eq_none.mp hn p hp
    simpa using this

namespace Example

def standard : List String := layers
example : (checkOrder standard).isOk = true := by decide
/-- L5 and L6 are both read-outs of L4: free; transposing them is accepted. -/
example : (checkOrder ["L0", "L1", "L2", "L3", "L4", "L6", "L5", "L7", "L8"]).isOk = true := by decide
/-- L3 consumes L2's transport: forced; transposing them is refused. -/
example : (checkOrder ["L0", "L1", "L3", "L2", "L4", "L5", "L6", "L7", "L8"]).isOk = false := by decide

end Example

/-! ## Degeneration is per module -/

/-- `[GM-TOP-006]`: the degeneration conditions, one per module; no tower-wide switch. -/
@[gaimua_req "GM-TOP-006"]
def degenerate (scope : String) : J (List String) :=
  if layers.contains scope then .ok [scope]
  else refuse "F-KRN-SINGLE-PATH" "scope"
    "there is no single degeneration path for the tower; each module degenerates under its own condition"

/-! ## Value-carrying and structure-carrying data -/

/-- The structure-carrying data of a kernel result (§28.8 `structure_digest` covers these alone). -/
structure Structure where
  site : String
  cover : List (List Nat)
  nerve : List (Nat × Nat)
  restrictions : String
  coefficients : String
  deriving DecidableEq, Repr

structure Result where
  structure_ : Structure
  values : List Int
  verdict : String
  deriving DecidableEq, Repr

/-- The store: keyed on structure. -/
abbrev Store := List (Structure × Result)

def Store.insert (s : Store) (r : Result) : Store :=
  if s.any (·.1 == r.structure_) then s else s ++ [(r.structure_, r)]

/-- Two results whose structures differ are two entries. -/
@[gaimua_req "GM-TOP-007"]
theorem insert_distinct (r₁ r₂ : Result) (h : r₁.structure_ ≠ r₂.structure_) :
    ((Store.insert (Store.insert [] r₁) r₂).map (·.1)) = [r₁.structure_, r₂.structure_] := by
  simp [Store.insert, h]

/-- `[GM-TOP-007]`: a query by values resolves only when all matching results share one structure. -/
@[gaimua_req "GM-TOP-007"]
def queryByValues (s : Store) (values : List Int) : J Result :=
  match s.filter (·.2.values == values) with
  | [] => refuse "F-KRN-STRUCTURE-ELIDED" "values" "no result has these values"
  | [(_, r)] => .ok r
  | (_, _) :: _ => refuse "F-KRN-STRUCTURE-ELIDED" "values"
      "results with these values have different structure-carrying inputs; query by structure"

/-! ## Channels and runtime checks -/

inductive Channel where
  | index | section_ | certificate
  deriving DecidableEq, Repr

/-- The runtime check of each layer's operational invariant (§28.3). -/
def checksFor : String → Option String
  | "L0" => some "site and cover hash"
  | "L1" => some "functoriality defect"
  | "L2" => some "permutation and base-change probes"
  | "L3" => some "fixpoint check and naturality residual"
  | "L4" => some "trace hash and comparison residual"
  | "L5" => some "provenance, closure and conditioning budget"
  | "L6" => some "support sieve and fragment flag"
  | "L7" => some "exact witness or undetermined"
  | "L8" => some "limit residual and openness witness"
  | _ => none

/-- The checks a caller receives for a layer: independent of the caller. -/
def callChecks (_caller : String) (layer : String) : Option String := checksFor layer

@[gaimua_req "GM-TOP-206"]
theorem checks_caller_independent (c₁ c₂ l : String) : callChecks c₁ l = callChecks c₂ l := rfl

/-- `[GM-TOP-206]`: one query on its three channels; a certificate feeds no primary loss; every check is enabled. -/
@[gaimua_req "GM-TOP-206"]
def checkRun (routes : List (Channel × String)) (disabled : List String) : J Unit := do
  req (routes.all fun (c, d) => match c with
    | .index => d == "site" | .section_ => d == "solver" || d == "primary_loss" | .certificate => d == "gate")
    "F-KRN-CHANNELS-MIXED" "routes"
    "the channels stay typed apart; the certificate channel is append-only, goes to the gate and feeds no primary loss"
  match disabled.head? with
  | some l => refuse "F-KRN-CHANNELS-MIXED" "checks" s!"the runtime check of {l} ({(checksFor l).getD "undeclared"}) is not disabled"
  | none => pure ()

end GaiMua.Kernel.Tower
