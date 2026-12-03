"""The local attack engine on the orchestration side (ring R3; M3.5, specification extension PRP).

A local task — a world, a local context (an object or a cover member of the site), a goal frozen by digest, its
imports, the admitted `Lit` hypotheses and a budget — is attacked by proposing (`gaimua.proposers`), submitting
every candidate to the Lean kernel, and repairing from the diagnostic of a refusal, within the budget. An accepted
candidate is a kernel receipt and enters the registry only through admission (E9); a refusal leaves a diagnostic,
which is a hint for the next attempt and never an obstruction; only a certificate accepted by ring R1 is a certified
obstruction. This package sequences and records; it decides nothing.
"""
