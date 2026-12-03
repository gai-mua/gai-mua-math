module

public import GaiMua.Core.Method.Registry
public import GaiMua.Core.Method.CostModels

/-!
# Campaign K4-M: the external route to the generalised Riemann hypothesis as a typed skeleton graph (M2.6)

The four layers of the external Lean development (`RH/ANALYSIS.md` §1.1–§1.4), written with the records of the
method calculus: each node is a role of a skeleton of our library, filled by the external argument with a stand-in,
and linked to declarations of the original (`decl:` full names, `ns:` namespaces, read from `RH/analysis/index.sqlite`;
cited, never copied) or to items of the note (`note:`). The external result is a claim not yet refereed: every node
carries status `Q`, and the graph asserts nothing about its truth. Edges go from a layer to the layer it rests on.

`graph_ok`: identifiers unique, every role a role of the named skeleton of the library, every node linked, every
status `Q`, every edge between nodes of the graph; the barrier of layer 4 is the located barrier of the cost model
`GaiMua.Method.CostModels.chainNaive` (`barrier_is_the_ledger's`), whose remedy is the averaging of layer 4.
-/

@[expose] public section

namespace GaiMua.Campaigns.K4M

open Method

structure Node where
  id : String
  layer : Nat
  skeleton : String
  role : String
  standIn : String
  links : List String
  status : String
  deriving Repr

def nodes : List Node := [
  -- the conclusion and the closing step
  ⟨"conclusion", 0, Library.positivity.id, "measured-quantity",
    "the Riemann hypothesis, from the half-plane form of the generalised hypothesis for every Dirichlet character",
    ["decl:riemannHypothesis", "decl:Formalism.VW.rh_of_every", "decl:UpperTheory.EveryCharacter"], "Q"⟩,
  -- layer 1: zero-freeness from a one-sided bound (Landau positivity)
  ⟨"L1-positive-form", 1, Library.positivity.id, "positive-form",
    "a weighted Chebyshev sum with nonnegative Dirichlet coefficients over a set of characters closed under inversion",
    ["decl:Formalism.HC.Level.ChebyshevGrowthImpliesZeroFree", "note:3", "note:footnote-3"], "Q"⟩,
  ⟨"L1-forcing", 1, Library.positivity.id, "measured-quantity",
    "Landau's theorem: a one-sided growth bound gives no zeros to the right of its exponent",
    ["decl:Formalism.HC.Level.ChebyshevGrowthImpliesZeroFree", "note:5"], "Q"⟩,
  -- layer 2: the one-sided bound from the arithmetic size of a tower of auxiliary fields
  ⟨"L2-tower", 2, Library.amplify.id, "multiplicative-quantity",
    "the fields cut out of cyclotomic fields by the character and two auxiliary primes",
    ["decl:UpperTheory.Top.IsChiField", "decl:UpperTheory.Top.WinPair", "note:11", "note:19"], "Q"⟩,
  ⟨"L2-size", 2, Library.amplify.id, "single-bound",
    "a square-root bound on the total length of Galois cohomology groups in the tower, on multiscale windows",
    ["decl:UpperTheory.Top.VVle", "decl:UpperTheory.Top.VWinAt", "decl:UpperTheory.Top.VWin",
     "decl:UpperTheory.Top.every_character_of_green_v_win"], "Q"⟩,
  ⟨"L2-comparison", 2, Library.amplify.id, "multiplicative-comparison",
    "special values at negative integers and the size of cohomology (Lichtenbaum-type correspondence)",
    ["note:footnote-6", "decl:UpperTheory.Lit.every_character_of_theta_integrals_local_matching"], "Q"⟩,
  -- layer 3: the arithmetic size from a Stepanov-type auxiliary construction
  ⟨"L3-auxiliary", 3, Library.auxFunction.id, "auxiliary",
    "a chain of iterated theta lifts between totally definite unitary groups",
    ["decl:Formalism.MainNotions.ZetaProductPairs.LiftChain", "note:8"], "Q"⟩,
  ⟨"L3-vanishing", 3, Library.auxFunction.id, "vanishing",
    "multiplicity won by the length of the chain, m about the square root of X",
    ["note:8", "decl:GlobalTheory.T.thetaChain_LValues_nonvanishing"], "Q"⟩,
  ⟨"L3-size-bound", 3, Library.auxFunction.id, "size-bound",
    "divisibility lower bounds through CM periods, Weyl and Siegel mass formulas",
    ["decl:GlobalTheory.T.meanLogPeriod_chowlaSelberg", "ns:Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula", "note:9",
     "note:10"], "Q"⟩,
  ⟨"L3-positivity", 3, Library.positivity.id, "positive-form",
    "every step of the chain a positive multiple of an L-value (Rallis inner product formula)",
    ["decl:GlobalTheory.T.thetaChain_steps_positive_multiple_of_LValue", "note:7"], "Q"⟩,
  -- layer 4: the forcing from an Arakelov slope inequality
  ⟨"L4-forcing", 4, Library.auxFunction.id, "size-bound",
    "integral, highly divisible and archimedean-small implies small (Bost's slope inequality, arithmetic heights)",
    ["ns:Formalism.MainNotions.HeightShare", "decl:GlobalTheory.IndefiniteRowSideFullHecke.ColumnSectionIdeal.HLat",
     "note:13"], "Q"⟩,
  ⟨"L4-barrier", 4, Library.amplify.id, "single-bound",
    "the cost of each lift stops the naive count at the exponent 2/3; crossed by averaging over Hecke characters",
    ["note:14", "note:15", "decl:UpperTheory.N.boundAtTwoThree_linked_of_recT"], "Q"⟩,
  ⟨"L4-residual", 4, Library.auxFunction.id, "size-bound",
    "the classes twisting cannot kill, handled by a weakening of Vandiver's conjecture",
    ["note:17", "note:footnote-6"], "Q"⟩]

/-- Edges: a node rests on the nodes listed with it. -/
def edges : List (String × String) := [
  ("conclusion", "L1-forcing"), ("L1-forcing", "L1-positive-form"), ("L1-positive-form", "L2-size"),
  ("L2-size", "L2-tower"), ("L2-size", "L2-comparison"), ("L2-size", "L3-auxiliary"), ("L3-auxiliary", "L3-vanishing"),
  ("L3-auxiliary", "L3-size-bound"), ("L3-auxiliary", "L3-positivity"), ("L3-size-bound", "L4-forcing"),
  ("L4-forcing", "L4-barrier"), ("L4-forcing", "L4-residual")]

def Node.ok (n : Node) : Bool :=
  !n.id.isEmpty && !n.standIn.isEmpty && !n.links.isEmpty && n.status == "Q" &&
    match declOf Library.all n.skeleton with
    | some d => d.roleNames.contains n.role
    | none => false

def ids : List String := nodes.map (·.id)

/-- **The graph is well formed**: unique identifiers, every role a role of its skeleton in the library, every node
linked and of status `Q`, every edge between nodes of the graph and going to a layer at least as deep. -/
@[gaimua_req "GM-MCL-031"]
theorem graph_ok :
    nodes.all Node.ok = true ∧ ids.Nodup ∧
      edges.all (fun (a, b) => ids.contains a && ids.contains b &&
        match nodes.find? (·.id == a), nodes.find? (·.id == b) with
        | some x, some y => decide (x.layer ≤ y.layer)
        | _, _ => false) = true := by
  decide +kernel

/-- Every layer from 1 to 4 has a node. -/
theorem four_layers : [1, 2, 3, 4].all (fun l => nodes.any (·.layer == l)) = true := by decide +kernel

/-- **The barrier of layer 4 is the ledger's**: the naive cost model of `CostModels` stops at a barrier whose remedy is
the averaging over Hecke characters that the node `L4-barrier` names. -/
@[gaimua_req "GM-MCL-031"]
theorem barrier_is_the_ledger's :
    CostModels.chainNaive.rows.any (·.remedy == "average over a family of Hecke characters (E6)") = true ∧
      (nodes.find? (·.id == "L4-barrier")).any (·.links.contains "note:15") = true := by
  decide +kernel

end GaiMua.Campaigns.K4M
