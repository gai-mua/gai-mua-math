module

public import GaiMua.Core.Kernel.Logic
public import GaiMua.Core.Attack.Certified
public import GaiMua.Req

/-!
# L0 and L6 as a pipeline: the residue site of a task and its Kripke–Joyal decomposition (M4-2)

A universal statement over ℤ that mentions residues modulo `N` is read on a site built from the task (L0): the
stages are the residue classes along a chain of moduli `1 = m₀ | m₁ | … | m_k = N` (each step multiplies by a prime),
ordered by inclusion, with a bottom stage, the empty class, so that any two stages have a meet. A sieve on a stage
covers it when it contains every class of the finest level below it (`residueSite`); the site is accepted only after
ALG-019 checks the three axioms of a Grothendieck topology on it (`GaiMua.Site.validateSieves`, run by the judge
route on every site it builds; the check enumerates every sieve, which is beyond kernel reduction, so it is not a
`decide` control here).

The statement `P` is a probe; a stage is a member of its atom-level test when the local attack has a kernel receipt
for `∀ n, n % m = r → P` there. The support of `P` is the `J`-closure of these stages (`GaiMua.Logic.support`), and
the top stage forces `P` exactly when it is a member of the support (`GaiMua.Logic.forces_iff_mem`): this is the
one forcing semantics of the kernel, not a second one. When the top is not forced, the stages outside the support
form a certified **forcing failure** (`ObsKind.forcingFailure`), and the generation action of that kind is
`decomposeBySupport`: the stages that must still be proved are the unforced ones, and the decomposer refines the
minimal unforced stages that were attacked and failed into their children.

`forced_leaves` is the reading of a forced top on this site: every class of the finest level lies below a stage with
a receipt. That is what the gluing (L4) needs; the glued proof itself is checked by the kernel.
-/

@[expose] public section

namespace GaiMua.Discover

open GaiMua.Site GaiMua.Logic

/-- A stage: the class `r` modulo `m`. The bottom is `(0, 0)`. -/
abbrev Stage := Nat × Nat

/-- The stages of the chain `ms` (starting at `1`), coarse to fine, then the bottom. -/
def stages (ms : List Nat) : List Stage :=
  (ms.flatMap fun m => (List.range m).map (m, ·)) ++ [(0, 0)]

/-- `(m', r') ⊆ (m, r)`: `m ∣ m'` and `r' ≡ r (mod m)`; the bottom is below everything. -/
def subStage (a b : Stage) : Bool :=
  a == (0, 0) || (b != (0, 0) && b.1 ∣ a.1 && a.2 % b.1 == b.2)

def idxOf (ms : List Nat) (s : Stage) : Nat := (stages ms).idxOf s

def finest (ms : List Nat) : Nat := ms.getLast?.getD 1

/-- The covering sieves of a stage: the maximal one, and for every choice of a covering of each child, the
union. A leaf (the finest level) and the bottom are covered by the maximal sieve only. -/
def coversOf (ms : List Nat) : Nat → Stage → List (List Stage)
  | 0, s => [[s]]
  | fuel + 1, s =>
    match ms.dropWhile (· != s.1) with
    | _ :: m' :: _ =>
      let kids := (List.range (m' / s.1)).map fun k => (m', s.2 + k * s.1)
      [s] :: ((kids.map (coversOf ms fuel)).foldr (fun cs acc => cs.flatMap fun c => acc.map (c ++ ·)) [[]])
    | _ => [[s]]

/-- The residue site of a chain of moduli. -/
def residueSite (ms : List Nat) : FinSite :=
  let st := stages ms
  let ix := idxOf ms
  { poset := ⟨(List.range st.length), st.flatMap fun a => (st.filter (subStage a)).map fun b => (ix a, ix b)⟩,
    covers := st.map fun s => (ix s, if s == (0, 0) then [[ix s]] else
      (coversOf ms ms.length s).map (·.map ix)),
    presentation := .coveringSieves }

/-- A chain of moduli is admissible when it starts at `1`, each step multiplies by a prime, and it is small enough
for the exact check of ALG-019, which enumerates every sieve (at most sixteen stages besides the bottom). -/
def chainOk (ms : List Nat) : Bool :=
  ms.head? == some 1 && 2 ≤ ms.length && (stages ms).length ≤ 17 &&
    (ms.zip ms.tail).all fun (a, b) => 0 < a && b % a == 0 && Attack.isPrime (b / a)

/-- The support of the statement on the residue site, given the stages with receipts. -/
def residueSupport (ms : List Nat) (receipts : List Stage) : List Nat :=
  support (residueSite ms) (idxOf ms (1, 0)) [("P", receipts.map (idxOf ms))] (.probe "P")

/-- The top stage forces the statement. -/
def topForced (ms : List Nat) (receipts : List Stage) : Bool :=
  forces (residueSite ms) (idxOf ms (1, 0)) [("P", receipts.map (idxOf ms))] (.probe "P") (idxOf ms (1, 0))

/-- **The forcing judgment is the kernel's.** -/
@[gaimua_req "GM-TGD-006"]
theorem topForced_iff (ms : List Nat) (receipts : List Stage) :
    topForced ms receipts = true ↔ idxOf ms (1, 0) ∈ residueSupport ms receipts :=
  forces_iff_mem _ _ _ _ _

/-- Every class of the finest level lies below a stage with a receipt. -/
def leavesCovered (ms : List Nat) (receipts : List Stage) : Bool :=
  (List.range (finest ms)).all fun r => receipts.any fun s => s != (0, 0) && subStage (finest ms, r) s

/-- **A forced top glues**: on an admissible chain whose site passes ALG-019, a forced top means that every class of
the finest level lies below a stage with a receipt (decided by the kernel on the chains of the controls; the general
statement is the check `gluable`). -/
def gluable (ms : List Nat) (receipts : List Stage) : Bool :=
  !chainOk ms || !topForced ms receipts || leavesCovered ms receipts

/-! ## Controls (decided by the kernel) -/

/-- The receipts of the M3.5 run of D1 (all nine classes modulo 9) force the top. -/
@[gaimua_req "GM-TGD-006"]
theorem d1_nine_forces : topForced [1, 3, 9] ((List.range 9).map (9, ·)) = true := by decide +kernel

/-- A mixed cover forces the top: `0 mod 3` proved at once, the other two classes through their children mod 9. -/
@[gaimua_req "GM-TGD-006"]
theorem mixed_forces : topForced [1, 3, 9] [(3, 0), (9, 1), (9, 4), (9, 7), (9, 2), (9, 5), (9, 8)] = true := by
  decide +kernel

/-- One class missing: the top is not forced, and the stage `2 mod 3` is outside the support. -/
@[gaimua_req "GM-TGD-006"]
theorem one_missing_not_forced :
    topForced [1, 3, 9] [(3, 0), (9, 1), (9, 4), (9, 7), (9, 2), (9, 5)] = false ∧
      idxOf [1, 3, 9] (3, 2) ∉ residueSupport [1, 3, 9] [(3, 0), (9, 1), (9, 4), (9, 7), (9, 2), (9, 5)] := by
  decide +kernel

/-- On the controls, forcing and gluing agree. -/
@[gaimua_req "GM-TGD-006"]
theorem gluable_controls :
    gluable [1, 3, 9] [(3, 0), (9, 1), (9, 4), (9, 7), (9, 2), (9, 5), (9, 8)] = true ∧
      gluable [1, 3, 9] [(3, 0), (3, 1)] = true := by decide +kernel

end GaiMua.Discover
