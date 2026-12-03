module

public import GaiMua.Req

/-!
# The resource envelope of the exact fragments (D31, M2.5-5)

Each exact fragment of the kernel is bounded, and the bound is a declared resource rather than a constant buried in
a checker: it is named here, reported by the kernel's `info` method, and quoted by every refusal that enforces it.
A request beyond an envelope is `unsupported`, never approximated.

| Envelope | Bound | What grows with it |
|---|---:|---|
| `context_site.contexts` | 16 | the sieves of each context, enumerated as down-closed subsets |
| `scheme.algebra_dimension` | 48 | structure-constant checks, cubic to quartic in the dimension |
| `msc.bank` | 24 | the members of the bank an MSC claim is verified against |
| `msc.candidates` | 1,000,000 | the families of the claimed size the uniqueness witness examines |
-/

@[expose] public section

namespace GaiMua.Resource

def contexts : Nat := 16
def algebraDimension : Nat := 48
def mscBank : Nat := 24
def mscCandidates : Nat := 1000000

/-- The envelope as the kernel reports it: name, bound, and what grows with it. -/
def envelope : List (String × Nat × String) := [
  ("context_site.contexts", contexts, "the sieves of each context, enumerated as down-closed subsets"),
  ("scheme.algebra_dimension", algebraDimension, "structure-constant checks, cubic to quartic in the dimension"),
  ("msc.bank", mscBank, "the members of the bank an MSC claim is verified against"),
  ("msc.candidates", mscCandidates, "the families of the claimed size the uniqueness witness examines")]

end GaiMua.Resource
