import GaiMua.Engine.Server.Judge
import GaiMua.Engine.Server.JudgeTopos
import GaiMua.Engine.Server.JudgeDiscovery
import GaiMua.Engine.Server.JudgeAttack
import GaiMua.Core.Discover.Adjoin
import GaiMua.Core.Campaigns.PathCount
import GaiMua.Core.Discover.Count
import GaiMua.Core.Discover.Holonomy
import GaiMua.Core.Campaigns.K7
import GaiMua.Core.Discovery.Benchmark

/-!
# The `judge` routes of the rediscovery ladder, round 3 (M4-8)

* `kummer_class` (R-2): the class of `d` modulo squares in `𝔽_p`; a nonzero class is a certified obstruction of kind
  `cech-class` (`GaiMua.Discover.Adjoin.kummer_none`), a split class returns its root (`kummer_some`).
* `path_count` (R-8): the zeros of the path quadric in `Aⁿ` modulo `q`, `A` the quadratic residues or a declared
  list, read from the proved tables (`GaiMua.Campaigns.PathCount.zeros_spec`).
* `real_invariant` (R-7): an invariant of the real stalk, the negative index modulo `m`, on a pair of diagonal
  forms (`GaiMua.Attack.signs`), and whether it separates them.
* `curve_count` (K3): on an algebra the engine wrote, whether it is a field (`GaiMua.Discover.Count.isField_sound`)
  and the number of points of `y² = x³ + a x + b` over it (`count_spec`).
* `twist_algebra` (R-2): the root checks on an algebra written by the engine and the element it names as the new
  coordinate (`rootChecks_sound`); étaleness is the separate judgment `etale` (ALG-027).
* `holonomy_class` (L7): a coherent descent datum that is not effective is a certified obstruction of kind
  `holonomy` — a closed walk with holonomy `h ≠ 1` (`GaiMua.Descent.holonomy_obstructs`) — with the order of `h`.
* `monodromy_invariant` (L7): the datum the engine wrote is the `n`-th tensor power of the obstructed one
  (`GaiMua.Descent.holonomy_pow`), and it is effective, its global object checked (`effective_sound`).
* `eta_coefficients` (K7): the coefficients of `η(q)² η(q¹¹)²` to order `N` (`GaiMua.Campaigns.K7.coeff`).
* `dbm_evaluate`, `dbm_compare` (Problem 13): the typed evaluation of one prediction of the discovery benchmark,
  and whether two results are comparable under their constitutions (`GaiMua.DiscoveryBenchmark`).
-/

namespace GaiMua.JudgeLadder

open GaiMua.Judge GaiMua.JudgeTopos GaiMua.Check GaiMua.Identity

def natsOf (j : Json) : List Nat := (arrOf j).filterMap fun | .int i => some i.toNat | _ => none

def kummerClass (p : Json) : Json :=
  let q := nat p "p"
  let d := nat p "d"
  if q < 3 || q > 100000 then reject "F-ETL-DEGREE-EXCEEDED" "p" "the exhaustive fragment admits odd p up to 100000"
  else match Discover.Adjoin.kummer q d with
    | none => value (.obj [("class", .str "cech-class"), ("p", .int q), ("d", .int d),
        ("certificate", .str "no residue 0..p-1 squares to d (exhaustion)"),
        ("theorem", .str "GaiMua.Discover.Adjoin.kummer_none")])
    | some r => value (.obj [("class", .str "split"), ("p", .int q), ("d", .int d), ("root", .int r),
        ("theorem", .str "GaiMua.Discover.Adjoin.kummer_some")])

def twistAlgebra (p : Json) : Json :=
  let A := JudgeDiscovery.algebraOf (sub p "algebra")
  let t := natsOf ((p.get? "t").getD .null)
  let cs := Discover.Adjoin.rootChecks A (nat p "d") t
  if !A.shaped then reject "F-ETC-FINITE-AS-ETALE" "algebra" "the structure constants are not a table over F_p"
  else if cs.all (·.2) then
    value (.obj [("class", .str "roots-exchanged"), ("checks", .obj (cs.map fun (n, b) => (n, .bool b))),
      ("decided_by", .str "GaiMua.Discover.Adjoin.rootChecks_sound (ring R1)")])
  else
    reject "F-ETL-FIBRE-UNVERIFIED" "t" s!"a root check failed: {(cs.filter (!·.2)).map (·.1)}"

def pathCount (p : Json) : Json :=
  let q := nat p "q"
  let n := nat p "n"
  let A := if str p "set" == "residues" then Campaigns.PathCount.residues q else natsOf ((p.get? "set").getD .null)
  if q < 2 || q > 200 || n < 1 || n > 12 then
    reject "F-GAT-EVIDENCE-ABSENT" "q" "the counted fragment admits 2 <= q <= 200 and 1 <= n <= 12"
  else if !(A.all (· < q)) then reject "F-GAT-EVIDENCE-ABSENT" "set" "every element of the set is a residue below q"
  else value (.obj [("q", .int q), ("n", .int n), ("set_size", .int A.length),
      ("zeros", .int (Campaigns.PathCount.zeros A q n)),
      ("decided_by", .str "GaiMua.Campaigns.PathCount.zeros_spec (ring R1)")])

def realInvariant (p : Json) : Json :=
  let f := JudgeAttack.intsOf ((p.get? "form").getD .null)
  let g := JudgeAttack.intsOf ((p.get? "other").getD .null)
  let m := nat p "modulus"
  if f.isEmpty || g.isEmpty || f.any (· == 0) || g.any (· == 0) || m < 2 then
    reject "F-PRP-OBSTRUCTION-MALFORMED" "form" "two nondegenerate diagonal forms and a modulus at least 2"
  else
    let a := (Attack.signs f).2 % m
    let b := (Attack.signs g).2 % m
    value (.obj [("form_value", .int a), ("other_value", .int b), ("separates", .bool (a != b)),
      ("invariant", .str s!"negative index modulo {m} at the real place")])

def curveCount (p : Json) : Json :=
  let A := JudgeDiscovery.algebraOf (sub p "algebra")
  let a := natsOf ((p.get? "a").getD .null)
  let b := natsOf ((p.get? "b").getD .null)
  if !A.shaped || A.p ^ A.n > 2401 || a.length != A.n || b.length != A.n then
    reject "F-GAT-EVIDENCE-ABSENT" "algebra" "a table over F_p with at most 2401 elements and coefficients in it"
  else if !Discover.Count.isField A then
    reject "F-ETL-FIBRE-UNVERIFIED" "algebra" "a nonzero element has no inverse: the algebra is not a field"
  else value (.obj [("field_size", .int (A.p ^ A.n)), ("points", .int (Discover.Count.countFast A a b)),
      ("decided_by", .str "GaiMua.Discover.Count.isField_sound, countFast_eq, count_spec (ring R1)")])

def holonomyClass (p : Json) : Json :=
  let D := Descent.datumOf (sub p "datum")
  match Descent.formation D with
  | .error (c, d) => reject c "datum" d
  | .ok () =>
    match Descent.coherence D with
    | some _ => reject "F-DSC-DEFECT-NONVANISHING" "comparisons" "the datum is not coherent on a triple overlap"
    | none =>
      match Descent.effectivity D with
      | .notEffective w h => value (.obj [("class", .str "holonomy"), ("walk", JudgeDiscovery.natsJ w), ("holonomy", Descent.ratJ h),
          ("order", match Descent.order h 24 with | some n => .int n | none => .null),
          ("theorem", .str "GaiMua.Descent.holonomy_obstructs")])
      | .effective _ => value (.obj [("class", .str "effective")])
      | .undetermined r => value (.obj [("class", .str "undetermined"), ("reason", .str r)])

def monodromyInvariant (p : Json) : Json :=
  let D := Descent.datumOf (sub p "datum")
  let E := Descent.datumOf (sub p "power")
  let n := nat p "n"
  if n == 0 || n > 24 then reject "F-DSC-FORMATION-FAILED" "n" "a tensor power from 1 to 24"
  else if E.charts != D.charts || E.comparisons != (D.pow n).comparisons then
    reject "F-DSC-FORMATION-FAILED" "power" s!"the datum is not the {n}-th tensor power of the obstructed datum"
  else match Descent.formation E with
    | .error (c, d) => reject c "power" d
    | .ok () =>
      match Descent.effectivity E with
      | .effective μ =>
        if Descent.checkGlobal E μ then
          value (.obj [("class", .str "effective"), ("n", .int n),
            ("trivialisation", .arr (μ.map fun (i, m) => .arr [.int i, Descent.ratJ m])),
            ("decided_by", .str "GaiMua.Descent.holonomy_pow, pow_closes, effective_sound (ring R1)")])
        else reject "F-DSC-GLOBAL-WITHOUT-EFFECTIVITY" "power" "the global object does not check"
      | _ => reject "F-DSC-GLOBAL-WITHOUT-EFFECTIVITY" "power" s!"the {n}-th tensor power is not effective"

def etaCoefficients (p : Json) : Json :=
  let N := nat p "order"
  if N == 0 || N > 5000 then reject "F-GAT-EVIDENCE-ABSENT" "order" "an order from 1 to 5000"
  else
    let s := Campaigns.K7.series N
    value (.obj [("order", .int N), ("coefficients", .arr (Json.int 0 :: (List.range N).map fun i => .int s[i]!)),
      ("reading", .str "the coefficient of q^n of q * prod (1 - q^k)^2 (1 - q^(11k))^2, n = 0 .. N"),
      ("decided_by", .str "GaiMua.Campaigns.K7.series, coeff_controls (ring R1)")])

def dbmItemOf (j : Json) : DiscoveryBenchmark.Item :=
  ⟨(j.getStr? "id").getD "", (j.getStr? "target").getD "", Check.strList j "variants", Check.strList j "premises",
    bool j "itemized", bool j "checker"⟩

def dbmPredOf (j : Json) : Option DiscoveryBenchmark.Prediction := do
  let k ← DiscoveryBenchmark.OutcomeKind.ofString ((j.getStr? "outcome_kind").getD "")
  pure ⟨(j.getStr? "item").getD "", (j.getStr? "variant").getD "", (j.getStr? "target").getD "", k,
    (j.getStr? "claimed_status").getD "", Check.strList j "premises", (j.getStr? "record").getD ""⟩

def dbmEvaluate (p : Json) : Json :=
  let v : Option DiscoveryBenchmark.Verdict := match str p "verdict" with
    | "accepted" => some .accepted | "refused" => some .refused | "not-run" => some .notRun | _ => none
  match dbmPredOf (sub p "prediction"), v with
  | some pr, some v =>
    let e := DiscoveryBenchmark.evaluate (dbmItemOf (sub p "item")) pr v
    let detail := match e with
      | .acceptedCandidate r | .refutedCandidate r | .abstained r | .unknown r | .timeout r | .budgetExhausted r
      | .internalFailure r | .infrastructureFailure r | .invalidOutput r | .unsupported r | .targetMutation r => r
      | .rejected b r => s!"{b}: {r}"
    value (.obj [("outcome", .str e.tag), ("detail", .str detail),
      ("decided_by", .str "GaiMua.DiscoveryBenchmark.evaluate, accepted_binds, absence_not_proof (ring R1)")])
  | none, _ => reject "F-GAT-EVIDENCE-ABSENT" "prediction" "the outcome kind is one of the sixteen of §113.12.2"
  | _, none => reject "F-GAT-EVIDENCE-ABSENT" "verdict" "accepted, refused or not-run"

def dbmConstOf (j : Json) : DiscoveryBenchmark.Constitution :=
  ⟨(j.getStr? "version").getD "", DiscoveryBenchmark.fieldNames.filterMap fun n => (j.getStr? n).map (n, ·)⟩

def dbmCompare (p : Json) : Json :=
  let a := dbmConstOf (sub p "a")
  let b := dbmConstOf (sub p "b")
  if !a.frozen || !b.frozen then reject "F-GAT-EVIDENCE-ABSENT" "a" "every one of the nine fields is frozen by digest"
  else
    let am := (p.getStr? "amendment").filter (!·.isEmpty)
    value (.obj [("comparable", .bool (DiscoveryBenchmark.comparable a b am)),
      ("changed", .arr ((DiscoveryBenchmark.fieldNames.filter fun n => a.fields.lookup n != b.fields.lookup n).map .str)),
      ("decided_by", .str "GaiMua.DiscoveryBenchmark.compare_sound (ring R1)")])

def route? (p : Json) : Option Json :=
  match str p "judgment" with
  | "curve_count" => some (curveCount p)
  | "real_invariant" => some (realInvariant p)
  | "path_count" => some (pathCount p)
  | "kummer_class" => some (kummerClass p)
  | "twist_algebra" => some (twistAlgebra p)
  | "holonomy_class" => some (holonomyClass p)
  | "monodromy_invariant" => some (monodromyInvariant p)
  | "eta_coefficients" => some (etaCoefficients p)
  | "dbm_evaluate" => some (dbmEvaluate p)
  | "dbm_compare" => some (dbmCompare p)
  | _ => none

def judgments : List String := ["kummer_class", "twist_algebra", "path_count", "real_invariant", "curve_count",
  "holonomy_class", "monodromy_invariant", "eta_coefficients", "dbm_evaluate", "dbm_compare"]

end GaiMua.JudgeLadder
