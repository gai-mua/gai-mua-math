/-!
`gaimua-compute COMMAND ARGS…` — the compiled computation base of the engine (M5, plan v6.2 S2.1, upgrade K5).

Results are proposals for the engine (ring R2). Nothing here is trusted: every value that enters a conclusion is
re-checked by the kernel or recomputed exactly.

Commands (one line of output each):
* `count p n M` — the number of points of the hypersurface `F = 0` in `P^n(F_p)`, `p` prime. `F` is given by `M`,
  a list `c:e0,e1,…,en;…` of monomials (coefficient `c` mod `p`, exponents `e_i`).
* `count2 p n M` — the same over `F_{p²}`, with `F_{p²} = F_p[i]/(i² − r)` for the least quadratic non-residue `r`.
* `powmod a e m` — `a^e mod m`.
-/

def powModN (a e m : Nat) : Nat := Id.run do
  let mut r := 1 % m
  let mut b := a % m
  let mut k := e
  while k > 0 do
    if k % 2 == 1 then r := r * b % m
    b := b * b % m
    k := k / 2
  return r

structure Mono where
  c : Nat
  e : Array Nat

def parseMonos (p : Nat) (s : String) : Array Mono :=
  ((s.splitOn ";").filter (· ≠ "")).toArray.map fun t =>
    match t.splitOn ":" with
    | [c, es] => { c := (c.toNat!) % p, e := ((es.splitOn ",").map String.toNat!).toArray }
    | _ => { c := 0, e := #[] }

/-- Evaluate `F` at a point of `F_p^{n+1}` (powers precomputed). -/
def evalF (p : Nat) (ms : Array Mono) (pw : Array (Array Nat)) (x : Array Nat) : Nat := Id.run do
  let mut s := 0
  for m in ms do
    let mut t := m.c
    for i in [0:m.e.size] do
      t := t * (pw[x[i]!]!)[m.e[i]!]! % p
    s := (s + t) % p
  return s

/-- Points of `F = 0` in `P^n(F_p)`: affine solutions with first nonzero coordinate equal to 1. -/
def countP (p n : Nat) (ms : Array Mono) : Nat := Id.run do
  let dmax := ms.foldl (fun a m => m.e.foldl max a) 0
  let pw : Array (Array Nat) := (Array.range p).map fun a => (Array.range (dmax + 1)).map fun k => powModN a k p
  let mut total := 0
  for lead in [0:n+1] do
    -- coordinates before `lead` are 0, `x_lead = 1`, the rest free
    let free := n - lead
    let cnt := p ^ free
    for idx in [0:cnt] do
      let mut x : Array Nat := Array.replicate (n + 1) 0
      x := x.set! lead 1
      let mut r := idx
      for j in [lead+1:n+1] do
        x := x.set! j (r % p)
        r := r / p
      if evalF p ms pw x == 0 then total := total + 1
  return total

def main (args : List String) : IO UInt32 := do
  match args with
  | ["count", p, n, m] =>
    let p := p.toNat!; let n := n.toNat!
    IO.println s!"{countP p n (parseMonos p m)}"
    return 0
  | ["powmod", a, e, m] =>
    IO.println s!"{powModN a.toNat! e.toNat! m.toNat!}"
    return 0
  | _ =>
    IO.eprintln "usage: gaimua-compute count p n MONOMIALS | powmod a e m"
    return 2
