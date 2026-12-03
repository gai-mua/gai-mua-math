module

public import GaiMua.Core.Kernel.Context

/-!
# Chapter 33: L6, the internal logic head

* **Booleanity is decided from the order on the atoms** (`[GM-TOP-091]`): on the context site the topos is Boolean
  exactly when the atom poset is an antichain ([S02, §3.5.2, p. 743]); a proper cover is not a ground
  (`boolean_iff_antichain`).
* **The build report** (`[GM-TOP-092]`, `[GM-TOP-093]`): Booleanity, the order-complex signature (the number of
  chains of each length), deletability exactly when the entailment relation is empty, and the disagreement flag
  when a greatest atom makes the shape trivial while the frame is not Boolean; the layer is never deleted on the
  shape signature alone.
* **Truth values are `J`-closed sieves** (`[GM-TOP-090]`). A tracked proposition of the geometric fragment —
  `⊤`, an atom-level probe, `∧`, `∨` — is evaluated to its support sieve on the context site: meets are
  intersections, joins the closure of the union. A stage forces the proposition exactly when it belongs to the
  support (`[GM-TOP-094]`, `forces_iff_mem`), never when the support is merely non-empty. Implication, negation and
  the universal quantifier are refused unless a flag admits them, and then marked site-local (`[GM-TOP-106]`).
* The naturality residual of the layer is zero by construction (`[GM-TOP-101]`): the support of a pulled-back
  proposition is the pullback of the support.
-/

@[expose] public section

namespace GaiMua.Logic

open Finite Site

/-! ## Booleanity and the build report -/

def strict (P : Poset) : List (Nat × Nat) := P.le.filter fun e => e.1 != e.2

def antichain (P : Poset) : Bool := (strict P).isEmpty

@[gaimua_req "GM-TOP-091"]
theorem boolean_iff_antichain (P : Poset) : antichain P = true ↔ ∀ e ∈ P.le, e.1 = e.2 := by
  simp only [antichain, strict, List.isEmpty_iff, List.filter_eq_nil_iff, bne_iff_ne, ne_eq, Decidable.not_not]

/-- The chains of each length of the strict order: the f-vector of the order complex, through `bound`. -/
def chains (P : Poset) (bound : Nat) : List Nat :=
  let s := strict P
  let ext (c : List Nat) : List (List Nat) := P.objects.filterMap fun y =>
    match c.getLast? with
    | some x => if s.contains (x, y) then some (c ++ [y]) else none
    | none => some [y]
  let levels := (List.range bound).foldl (fun (acc : List (List (List Nat))) _ =>
    acc ++ [(acc.getLast?.getD []).flatMap ext]) [P.objects.map ([·])]
  (levels.map (·.length)).filter (· > 0)

def greatest (P : Poset) : Bool := P.objects.any fun g => P.objects.all fun x => P.leq x g

structure Report where
  boolean : Bool
  deletable : Bool
  signature : List Nat
  shapeTrivial : Bool
  disagreement : Bool

/-- `[GM-TOP-092]`, `[GM-TOP-093]`: the build-time report. -/
@[gaimua_req "GM-TOP-092" "GM-TOP-093"]
def buildReport (P : Poset) : Report :=
  let b := antichain P
  let g := greatest P
  ⟨b, b, chains P P.objects.length, g || b, g && !b⟩

/-- The layer is reported deletable exactly when the classifier is Boolean; a trivial shape is not enough. -/
@[gaimua_req "GM-TOP-093"]
theorem deletable_iff_boolean (P : Poset) : (buildReport P).deletable = (buildReport P).boolean := rfl

/-- `[GM-TOP-093]`: deleting the layer is admitted only on the Booleanity check. -/
@[gaimua_req "GM-TOP-093" "GM-TOP-091"]
def deleteLayer (P : Poset) (ground : String) : R Unit :=
  if ground != "booleanity" then .error ("F-LOG-COVER-AS-BOOLEANITY", s!"the layer is deleted only on the Booleanity of the classifier, not on {ground}")
  else need (antichain P) "F-LOG-DELETED-ON-SHAPE" "the classifier is not Boolean: the atom poset is not an antichain"

/-! ## Forcing on the geometric fragment -/

inductive Formula where
  | top
  | probe (name : String)
  | conj (a b : Formula)
  | disj (a b : Formula)
  | impl (a b : Formula)
  | neg (a : Formula)
  | all (a : Formula)

def Formula.geometric : Formula → Bool
  | .top => true
  | .probe _ => true
  | .conj a b => a.geometric && b.geometric
  | .disj a b => a.geometric && b.geometric
  | _ => false

/-- The support of a geometric formula on the contexts below `u`: the stages at which it holds, a `J`-closed sieve.
`probes` gives, for each probe, the contexts at which its atom-level test holds. -/
def support (S : FinSite) (u : Nat) (probes : List (String × List Nat)) : Formula → List Nat
  | .top => S.poset.down u
  | .probe n => closure S u ((S.poset.down u).filter fun v => ((probes.lookup n).getD []).contains v)
  | .conj a b => (support S u probes a).filter (support S u probes b).contains
  | .disj a b => closure S u (support S u probes a ++ support S u probes b)
  | _ => []

/-- `[GM-TOP-094]`: a stage forces a formula exactly when it is a member of the support sieve. -/
@[gaimua_req "GM-TOP-094" "GM-TOP-090"]
def forces (S : FinSite) (u : Nat) (probes : List (String × List Nat)) (φ : Formula) (stage : Nat) : Bool :=
  (support S u probes φ).contains stage

@[gaimua_req "GM-TOP-094"]
theorem forces_iff_mem (S : FinSite) (u : Nat) (pr : List (String × List Nat)) (φ : Formula) (st : Nat) :
    forces S u pr φ st = true ↔ st ∈ support S u pr φ := by
  simp [forces]

/-- A conjunction is forced exactly when both conjuncts are. -/
@[gaimua_req "GM-TOP-094"]
theorem forces_conj (S : FinSite) (u : Nat) (pr : List (String × List Nat)) (a b : Formula) (st : Nat) :
    forces S u pr (.conj a b) st = true ↔ forces S u pr a st = true ∧ forces S u pr b st = true := by
  simp [forces, support, List.mem_filter]

/-- `[GM-TOP-090]`, `[GM-TOP-106]`: evaluate a tracked proposition; a non-geometric one only under the flag, and
then site-local. -/
@[gaimua_req "GM-TOP-090" "GM-TOP-106"]
def evaluate (S : FinSite) (u : Nat) (probes : List (String × List Nat)) (φ : Formula) (nonGeometric : Bool) :
    R (List Nat × Bool) :=
  if φ.geometric then .ok (support S u probes φ, false)
  else if nonGeometric then .ok ([], true)
  else .error ("F-LOG-NONGEOMETRIC-SILENT",
    "a non-geometric proposition is refused by default; with the flag it is recorded as site-local and non-transportable")

/-! ## Comparison of propositions (`[GM-TOP-099]`, `[GM-TOP-100]`) -/

/-- Two supports are comparable when one is contained in the other; otherwise the propositions are incomparable,
whatever their fractions. -/
def compare (a b : List Nat) : String :=
  if a.all b.contains && b.all a.contains then "EqualSupport"
  else if a.all b.contains then "Below"
  else if b.all a.contains then "Above"
  else "Incomparable"

end GaiMua.Logic
