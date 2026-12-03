import GaiMua.Engine.Server.Judge
import GaiMua.Engine.LinAlg
import GaiMua.Engine.Server.JudgeTopos
import GaiMua.Core.Attack.Certified
import GaiMua.Core.Attack.PrattCheck

/-!
# The `judge` routes of the certified obstructions (M3.5-4)

`span_obstruction` (LT-C): the engine (ring R2) looks for a dual vector in the null space of the generators that
pairs nonzero with the target, or for coefficients that reach it; whichever it finds is handed to the checker of
ring R1 (`GaiMua.Attack.checkSpan`, or the exact comparison `combo = t`), and only an accepted certificate is
reported. `local_invariant_obstruction` (LT-Q): the submitted pair of diagonal forms is judged by
`GaiMua.Attack.checkLocalInvariant`; the local data computed at each prime are returned with the verdict.
-/

namespace GaiMua.JudgeAttack

open GaiMua.Judge GaiMua.LinAlg GaiMua.JudgeTopos

/-- Integers of a request: JSON integers, or decimal strings for integers beyond the canonical range `2⁵³`
(D61, upgrade K1; JCS keeps its bound). -/
def intOf? : Json → Option Int
  | .int i => some i
  | .str s => s.toInt?
  | _ => none

def intsOf (j : Json) : List Int := (arrOf j).filterMap intOf?

def natsOf (j : Json) : List Nat := (arrOf j).filterMap fun x => (intOf? x).bind fun i => if 0 ≤ i then some i.toNat else none

/-- A Pratt certificate: `[[p, a, [[q, e], …]], …]`, every number a JSON integer or a decimal string. -/
def certOf (j : Json) : List (Nat × Nat × List (Nat × Nat)) :=
  (arrOf j).filterMap fun e =>
    match arrOf e with
    | [p, a, fs] =>
      match (natsOf (.arr [p, a])) with
      | [p', a'] => some (p', a', (arrOf fs).filterMap fun qe => match natsOf qe with | [q, k] => some (q, k) | _ => none)
      | _ => none
    | _ => none

def spanObstruction (p : Json) : Json :=
  let ks := matOf ((p.get? "generators").getD .null)
  let t := vecOf ((p.get? "target").getD .null)
  let n := t.length
  if n == 0 || !(ks.all (·.length == n)) then
    reject "F-PRP-OBSTRUCTION-MALFORMED" "generators" "the generators and the target are vectors of one positive length"
  else
  -- engine (R2): coefficients reaching the target, else a separating vector of the null space of the generators
  match Engine.LinAlg.solve (Engine.LinAlg.transpose ks n) t ks.length with
  | some c =>
    if combo ks c n == t then
      value (.obj [("class", .str "in-span"), ("coefficients", vecJ c),
        ("reading", .str "the target is a combination of the generators; no obstruction")])
    else undetermined "the coefficients did not pass the comparison"
  | none =>
    match (Engine.LinAlg.nullspace ks n).find? (fun w => Attack.checkSpan ks n t w) with
    | some w => value (.obj [("class", .str "span-obstruction"), ("dual_certificate", vecJ w),
        ("pairing", ratJ (dot t w)),
        ("reading", .str "no combination of these generators reaches the target; a new generator is needed")])
    | none => undetermined "no dual certificate passed the checker"

def localJ (f : List Int) (q : Nat) : Json :=
  let (r, (v, u), h) := Attack.localAt f q
  .obj [("prime", .int q), ("rank", .int r), ("disc_square_class", .arr [.int v, .int u]), ("hasse", .int h)]

/-- The local data by the fast functions (`Attack.localAtFast_eq`: the same values), primes as strings. -/
def localJFast (f : List Int) (q : Nat) : Json :=
  let (r, (v, u), h) := Attack.localAtFast f q
  .obj [("prime", .str (toString q)), ("rank", .int r), ("disc_square_class", .arr [.int v, .str (toString u)]),
    ("hasse", .int h)]

/-- `local_invariant_obstruction_cert` (D61, K2–K3): the pair is judged by `Attack.checkLocalInvariantCert`, every
listed prime carrying a Pratt certificate (`Attack.localInvariantCert_sound`). -/
def localInvariantObstructionCert (p : Json) : Json :=
  let f := intsOf ((p.get? "form").getD .null)
  let g := intsOf ((p.get? "other").getD .null)
  let primes := natsOf ((p.get? "primes").getD .null)
  let cert := certOf ((p.get? "certificate").getD .null)
  if f.isEmpty || g.isEmpty || primes.isEmpty then
    reject "F-PRP-OBSTRUCTION-MALFORMED" "form" "two nonempty diagonal forms and a nonempty list of primes"
  else if Attack.checkLocalInvariantCert f g primes cert then
    value (.obj [("class", .str "local-invariant-obstruction"),
      ("data", .obj [("form", .arr (primes.map (localJFast f))), ("other", .arr (primes.map (localJFast g))),
        ("signatures", .arr [.arr [.int (Attack.signs f).1, .int (Attack.signs f).2],
          .arr [.int (Attack.signs g).1, .int (Attack.signs g).2]])]),
      ("certified_primes", .int primes.length),
      ("reading", .str "equal local data at the listed certified primes, different signatures: these data do not decide it")])
  else
    reject "F-PRP-OBSTRUCTION-REFUSED" "form"
      "the pair is not a certificate: a form is degenerate, a prime lacks a valid Pratt certificate, the local data differ, or the signatures agree"

/-- `prime_certificate` (D61, K2): the primes a Pratt certificate proves (`Attack.certPrimes_sound`). -/
def primeCertificate (p : Json) : Json :=
  match Attack.certPrimes (certOf ((p.get? "certificate").getD .null)) with
  | some ps => value (.obj [("primes", .arr (ps.map fun q => .str (toString q))),
      ("reading", .str "each listed number is prime (Lucas–Pratt)")])
  | none => reject "F-PRP-OBSTRUCTION-REFUSED" "certificate" "an entry of the certificate fails"

def localInvariantObstruction (p : Json) : Json :=
  let f := intsOf ((p.get? "form").getD .null)
  let g := intsOf ((p.get? "other").getD .null)
  let primes := (arrOf ((p.get? "primes").getD .null)).filterMap fun | .int i => some i.toNat | _ => none
  if f.isEmpty || g.isEmpty || primes.isEmpty then
    reject "F-PRP-OBSTRUCTION-MALFORMED" "form" "two nonempty diagonal forms and a nonempty list of primes"
  else
  let data := .obj [("form", .arr (primes.map (localJ f))), ("other", .arr (primes.map (localJ g))),
    ("signatures", .arr [.arr [.int (Attack.signs f).1, .int (Attack.signs f).2],
      .arr [.int (Attack.signs g).1, .int (Attack.signs g).2]])]
  if Attack.checkLocalInvariant f g primes then
    value (.obj [("class", .str "local-invariant-obstruction"), ("data", data),
      ("reading", .str "equal local data at the listed primes, different signatures: these data do not decide it")])
  else
    reject "F-PRP-OBSTRUCTION-REFUSED" "form"
      "the pair is not a certificate: a form is degenerate, a prime is not prime, the local data differ, or the signatures agree"

/-- The local data of one diagonal form at the listed primes, as the checker computes them (no verdict; for the
mirror of the search, ring R3, to be checked against). -/
def localData (p : Json) : Json :=
  let f := intsOf ((p.get? "form").getD .null)
  let primes := (arrOf ((p.get? "primes").getD .null)).filterMap fun | .int i => some i.toNat | _ => none
  if f.isEmpty || f.any (· == 0) || primes.isEmpty || !primes.all Attack.isPrime then
    reject "F-PRP-OBSTRUCTION-MALFORMED" "form" "a nondegenerate diagonal form and a nonempty list of primes"
  else value (.obj [("data", .arr (primes.map (localJ f))),
    ("signature", .arr [.int (Attack.signs f).1, .int (Attack.signs f).2])])

def route? (p : Json) : Option Json :=
  match str p "judgment" with
  | "local_data" => some (localData p)
  | "span_obstruction" => some (spanObstruction p)
  | "local_invariant_obstruction" => some (localInvariantObstruction p)
  | "local_invariant_obstruction_cert" => some (localInvariantObstructionCert p)
  | "prime_certificate" => some (primeCertificate p)
  | _ => none

def judgments : List String := ["span_obstruction", "local_invariant_obstruction", "local_data",
  "local_invariant_obstruction_cert", "prime_certificate"]

end GaiMua.JudgeAttack
