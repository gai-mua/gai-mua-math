import GaiMua.Core.Method.Entries

/-!
# Substitute search (ring R2; E1, `[GM-MCL-006]`)

Given a skeleton and a target world, substitute search lists, for every role, the registered stand-ins of the world
(`GaiMua.Method.candidates`), forms the combinations in a fixed order within a budget, and renders each as a Lean
statement — the conclusion of the skeleton for the world's instance — and a Lean proof term — the skeleton's
soundness applied to the instance and to one certificate per role. Nothing here is trusted: the kernel service
elaborates each pair and replays it through the kernel (`method.check`), and only an accepted pair is returned. A
role without a stand-in is not searched over: the plan reports it as a role gap.
-/

namespace GaiMua.Method.Substitute

/-- The cartesian product of the candidate lists, in order, of at most `budget` combinations. -/
def combos : List (List Entry) → Nat → List (List Entry)
  | [], _ => [[]]
  | cs :: rest, budget =>
    (cs.flatMap fun e => (combos rest budget).map (e :: ·)).take budget

/-- The lemma that turns one certificate per role into `Certified` for a skeleton of `k` roles. -/
def certifiedLemma : Nat → Option String
  | 2 => some "GaiMua.Method.certified2"
  | 3 => some "GaiMua.Method.certified3"
  | 4 => some "GaiMua.Method.certified4"
  | _ => none

def statementOf (b : Binding) : String := s!"({b.skeletonTerm}).concl ({b.instanceTerm})"

def proofOf (b : Binding) (lemma : String) (certs : List String) : String :=
  s!"({b.skeletonTerm}).apply ({b.instanceTerm}) ({lemma}.2 ⟨{String.intercalate ", " (certs.map (s!"({·})"))}⟩)"

/-- The candidate assemblies of a skeleton in a world: every combination of registered stand-ins, within budget. -/
def assemblies (reg : List Entry) (d : SkeletonDecl) (world : String) (budget : Nat) : List (List Entry) :=
  combos (d.roles.map fun r => candidates reg d.id world r.name) budget

end GaiMua.Method.Substitute
