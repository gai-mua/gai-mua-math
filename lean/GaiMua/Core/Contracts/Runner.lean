module

public import GaiMua.Core.Contracts.Registry
public import GaiMua.Core.Bytes.Sha256

/-!
# The contract runner's verdicts (`[GM-ALG-015]`, `[GM-ALG-016]`, `[GM-ALG-019]`, `[GM-ALG-021]`, `[GM-ALG-022]`)

The runner (ring R3, `gaimua.contracts.runner`) executes every bound contract's five test obligations against the
kernel; this module decides what the results mean.

* **Provenance** (`contractHash`, `judgeProvenance`): a contract's hash is the digest of its register row; an outcome
  is accepted only with the contract's hash and the digest of the request it answers.
* **The suite** (`judgeSuite`, `[GM-ALG-015]`, `[GM-ALG-016]`, `[GM-ALG-022]`): every bound contract carries the five
  controls; its negative control exercises the prohibited conclusion of the frozen ledger (`F-ALG-NEGATIVE-CONTROL-ABSENT`);
  the suite mutates output envelopes as well as inputs (`F-ALG-ENVELOPE-UNTESTED`).
* **The verdict** (`verdict`, `[GM-ALG-019]`): validated, rejected, inconclusive or out of scope. A contract is
  validated only when all five controls behaved as required (`verdict_validated`); an absent binding is out of scope;
  a verdict is not read as equivalence, proof discovery or admission (`readVerdict`).
* **Rendering** (`renderMatches`, `[GM-ALG-021]`): a rendered contract reproduces the ledger's nine field values.
-/

@[expose] public section

namespace GaiMua.Contracts.Runner

open Finite Check

/-! ## Provenance -/

def rowText (c : Contract) : String := "|".intercalate [c.id, c.title, c.cls.code, c.binding, c.term]

/-- The hash of a contract: the digest of its row in the frozen register. -/
def contractHash (id : String) : Option String :=
  (find? id).map fun c => Hex.encode (Sha256.hash (rowText c).toUTF8)

/-- `[GM-ALG-016]`: an outcome is accepted with its contract's hash and the digest of the request it answers. -/
@[gaimua_req "GM-ALG-016"]
def judgeProvenance (o : Json) (requestDigest : String) : Except Refusal Unit :=
  judgeEnvelope o >>= fun _ =>
  if o.getStr? "contract_hash" == contractHash ((o.getStr? "contract_id").getD "") then
    if o.getStr? "input_hash" == some requestDigest then .ok ()
    else .error ⟨"F-ALG-EVIDENCE-ABSENT", "input_hash", "the outcome does not answer the request it is presented with"⟩
  else .error ⟨"F-ALG-EVIDENCE-ABSENT", "contract_hash", "the outcome does not carry its contract's hash in the frozen register"⟩

theorem judgeProvenance_sound {o : Json} {d : String} (h : judgeProvenance o d = .ok ()) :
    o.getStr? "contract_hash" = contractHash ((o.getStr? "contract_id").getD "") ∧ o.getStr? "input_hash" = some d := by
  unfold judgeProvenance at h
  obtain ⟨_, -, h⟩ := bind_ok h
  split at h
  · rename_i h1
    split at h
    · rename_i h2
      exact ⟨by simpa using h1, by simpa using h2⟩
    · cases h
  · cases h

/-! ## The five controls and the suite -/

/-- What one contract's controls observed: whether each behaved as the contract requires. -/
structure Controls where
  id : String
  positive : Bool
  negative : Bool
  /-- The prohibited conclusion the negative control asserted, and the code it was refused with. -/
  negativeClaim : String
  boundary : Bool
  envelope : Bool
  provenance : Bool
  deriving DecidableEq, Repr

def uncovered (ctl : List Controls) : Option Contract :=
  register.find? fun c => c.implementedBy.isSome && !(ctl.any (·.id == c.id))

def unnamed (prohibited : List (String × String)) (ctl : List Controls) : Option Controls :=
  ctl.find? fun k => k.negativeClaim.isEmpty || (prohibited.lookup k.id).isNone

/-- `[GM-ALG-015]`, `[GM-ALG-016]`, `[GM-ALG-022]`: the suite covers every bound contract with the five controls,
each negative control naming the prohibited conclusion, each mutating the output envelope. -/
@[gaimua_req "GM-ALG-015" "GM-ALG-016" "GM-ALG-022"]
def judgeSuite (prohibited : List (String × String)) (ctl : List Controls) : R Unit :=
  match uncovered ctl with
  | some c => .error ("F-ALG-NEGATIVE-CONTROL-ABSENT", s!"{c.id} is bound and the suite runs none of its controls")
  | none =>
    match unnamed prohibited ctl with
    | some k => .error ("F-ALG-NEGATIVE-CONTROL-ABSENT",
        s!"{k.id}: the negative control does not exercise the prohibited conclusion of the frozen ledger")
    | none => need (ctl.all (·.envelope)) "F-ALG-ENVELOPE-UNTESTED"
        "every contract's output envelope is mutated and the mutated result rejected"

theorem judgeSuite_covers {ps : List (String × String)} {ctl : List Controls} (h : judgeSuite ps ctl = .ok ()) :
    ∀ c ∈ register, c.implementedBy.isSome = true → ∃ k ∈ ctl, k.id = c.id := by
  intro c hc hb
  unfold judgeSuite at h
  split at h
  · cases h
  · rename_i hn
    unfold uncovered at hn
    have := List.find?_eq_none.mp hn c hc
    rw [hb, Bool.true_and, Bool.not_eq_true, Bool.not_eq_false'] at this
    obtain ⟨k, hk, he⟩ := List.any_eq_true.mp this
    exact ⟨k, hk, by simpa using he⟩

/-! ## The verdict -/

inductive Verdict where
  | validated | rejected | inconclusive | outOfScope
  deriving DecidableEq, Repr

def Verdict.tag : Verdict → String
  | .validated => "validated"
  | .rejected => "rejected"
  | .inconclusive => "inconclusive"
  | .outOfScope => "out_of_scope"

/-- `[GM-ALG-019]`: an absent binding is out of scope; a failed refusal (negative, boundary, envelope, provenance)
rejects; a failed positive control is inconclusive; all five validate. -/
@[gaimua_req "GM-ALG-019"]
def verdict (c : Contract) (k : Option Controls) : Verdict :=
  match c.implementedBy, k with
  | none, _ => .outOfScope
  | some _, none => .inconclusive
  | some _, some k =>
    if !(k.negative && k.boundary && k.envelope && k.provenance) then .rejected
    else if k.positive then .validated else .inconclusive

@[gaimua_req "GM-ALG-019"]
theorem verdict_validated {c : Contract} {k : Option Controls} (h : verdict c k = .validated) :
    c.implementedBy.isSome = true ∧ ∃ k', k = some k' ∧ k'.positive ∧ k'.negative ∧ k'.boundary ∧ k'.envelope ∧
      k'.provenance := by
  unfold verdict at h
  split at h
  · cases h
  · cases h
  · rename_i b _ k'
    split at h
    · cases h
    · rename_i hn
      split at h
      · rename_i hp
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hn
        simp_all
      · cases h

/-- `[GM-ALG-019]`: a verdict is not read as equivalence, proof discovery or admission. -/
@[gaimua_req "GM-ALG-019"]
def readVerdict (reading : String) : R Unit :=
  need (!["equivalence", "proof_discovery", "admission", "proof"].contains reading) "F-ALG-VERDICT-INFLATED"
    s!"a verification verdict is not {reading}"

/-! ## The proof-receipt audit (`[GM-ALG-029]`) -/

/-- A proof receipt is issued by an audit whose implementation is independent of the producer's. -/
@[gaimua_req "GM-ALG-029"]
def auditReceipt (producerImplementation auditorImplementation : String) : R Unit :=
  need (!auditorImplementation.isEmpty && auditorImplementation != producerImplementation) "F-KFC-SELF-REPLAY"
    "a receipt is not issued from a replay by the implementation that produced the candidate"

/-! ## Rendering -/

/-- `[GM-ALG-021]`: a rendered contract reproduces the nine field values of the frozen ledger. -/
@[gaimua_req "GM-ALG-021"]
def renderMatches (ledger rendered : List (String × String)) : R Unit :=
  match ["title", "class", "binding", "input", "success", "scope", "termination", "failure", "prohibited"].find?
      fun f => ledger.lookup f != rendered.lookup f || (ledger.lookup f).isNone with
  | some f => .error ("F-ALG-SCHEMA-RESEMBLES", s!"the rendered {f} is not the frozen ledger's value")
  | none => .ok ()

end GaiMua.Contracts.Runner
