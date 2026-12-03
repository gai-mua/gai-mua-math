import GaiMua.Core.Artifact.Graph

/-!
# Graph search (ring R2, untrusted): topological orders, cycles, stale sets

These functions only propose certificates. Every answer they give is checked by `GaiMua.Graph.checkOrder`,
`checkCycle` or `checkStale` before anything rests on it, so an error here can only make a judgment undecided,
never wrong.
-/

namespace GaiMua.Engine.Graph

open GaiMua.Graph

def nodesOf (edges : List Edge) (extra : List String) : List String :=
  (extra ++ edges.flatMap fun e => [e.1, e.2]).eraseDups

/-- Kahn's algorithm with a fuel bound of the number of nodes. -/
def kahn (edges : List Edge) (nodes : List String) : Nat → List String → List String → Option (List String)
  | 0, _, acc => if acc.length == nodes.length then some acc.reverse else none
  | fuel + 1, remaining, acc =>
    if remaining.isEmpty then some acc.reverse
    else
      match remaining.find? (fun n => !edges.any fun e => e.2 == n && remaining.contains e.1) with
      | some n => kahn edges nodes fuel (remaining.erase n) (n :: acc)
      | none => none

def topoOrder (edges : List Edge) (extra : List String := []) : Option (List String) :=
  let ns := nodesOf edges extra
  kahn edges ns (ns.length + 1) ns []

/-- Walk predecessors inside the nodes Kahn could not remove until a node repeats; the repeated segment
is a cycle (path order follows the edges). -/
def findCycle (edges : List Edge) (extra : List String := []) : Option (List String) :=
  let ns := nodesOf edges extra
  -- the nodes left when no source remains
  let rec strip : Nat → List String → List String
    | 0, r => r
    | k + 1, r =>
      match r.find? (fun n => !edges.any fun e => e.2 == n && r.contains e.1) with
      | some n => strip k (r.erase n)
      | none => r
  let left := strip (ns.length + 1) ns
  match left with
  | [] => none
  | start :: _ =>
    let rec walk : Nat → String → List String → Option (List String)
      | 0, _, _ => none
      | k + 1, cur, path =>
        match path.idxOf? cur with
        | some i => some (path.take (i + 1))
        | none =>
          match edges.find? (fun e => e.2 == cur && left.contains e.1) with
          | some e => walk k e.1 (cur :: path)
          | none => none
    walk (left.length + 2) start []

/-- The stale set: every node reachable from a seed against the direction of dependency. -/
def staleSet (edges : List Edge) (seeds : List String) : List String :=
  let rec grow : Nat → List String → List String
    | 0, s => s
    | k + 1, s =>
      let s' := (s ++ (edges.filter (fun e => s.contains e.2)).map (·.1)).eraseDups
      if s'.length == s.length then s else grow k s'
  grow ((nodesOf edges seeds).length + 1) seeds.eraseDups

end GaiMua.Engine.Graph
