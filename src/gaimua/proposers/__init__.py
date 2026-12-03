"""Proposers: the untrusted side of the local attack engine (ring R3; M3.5, specification extension PRP).

A proposer turns a proposal request — inert bytes: a task digest, a statement, its imports, retrieved premises and
the diagnostics of the previous attempt — into typed candidates: a whole proof, one tactic, a lemma with its proof,
or a proposal to extend a world. Nothing it returns is a judgment. Every candidate goes to the Lean kernel (`check`,
or the `proof_search` and `proof_repair` routes, ALG-114 and ALG-116); an untrusted proposal service does not affect
the acceptance relation (`[GM-FML-003]`). The backends are three layers (D40): a local open-weight model, a hosted
model (reserved, off by default) and MCP (reserved). This package holds no kernel client, no store writer, no
signing key and no command line (import-linter contract); the orchestration that submits candidates to the kernel
and records the outcome in the ledger is `gaimua.attack`.
"""
