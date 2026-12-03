import GaiMua.Core.Universe.Twin

/-!
# A rank certificate for an authority graph (ring R2)

Untrusted search for `GaiMua.Universe.Twin.checkAuthority`: the length of the longest authority path ending at each
node, by relaxation over the authority edges. On an acyclic authority graph the rank strictly increases along every
authority edge; on a cyclic one no rank does, and the check in ring R1 refuses whatever this proposes.
-/

namespace GaiMua.Engine.Rank

open Universe.Twin

def nodes (es : List Edge) : List String := (es.flatMap fun e => [e.src, e.tgt]).eraseDups

def relax (es : List Edge) (r : List (String × Nat)) : List (String × Nat) :=
  r.map fun (n, k) =>
    let m := (es.filter fun e => e.kind == .authority && e.tgt == n).foldl
      (fun acc e => max acc (rankOf r e.src + 1)) k
    (n, m)

def rank (es : List Edge) : List (String × Nat) :=
  let ns := nodes es
  (List.range (ns.length + 1)).foldl (fun r _ => relax es r) (ns.map (·, 0))

end GaiMua.Engine.Rank
