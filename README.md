# GAI-MUA Math 1.0 (Topos-MoE)

<p align="center"><img src="assets/banner.png" alt="GAI-MUA Math 1.0 (Topos-MoE)"></p>

<p align="center">
<a href="https://doi.org/10.5281/zenodo.24745089"><img src="https://zenodo.org/badge/DOI/10.5281/zenodo.24745089.svg" alt="DOI"></a>
<a href="https://hexagonmath.org/2612.00326"><img src="https://img.shields.io/badge/Hexagon-2612.00326-1f6feb" alt="Hexagon 2612.00326"></a>
<a href="https://doi.org/10.5281/zenodo.24745109"><img src="https://img.shields.io/badge/specification-1.0.0-6b4fbb" alt="Specification"></a>
<a href="https://doi.org/10.5281/zenodo.24745118"><img src="https://img.shields.io/badge/paper-1.0.0-0b7285" alt="Paper"></a>
<a href="https://orcid.org/0009-0000-8718-222X"><img src="https://img.shields.io/badge/ORCID-0009--0000--8718--222X-A6CE39?style=flat" alt="ORCID 0009-0000-8718-222X"></a>
<a href="LICENSE"><img src="https://img.shields.io/badge/licence-Apache--2.0-blue" alt="Apache-2.0"></a>
<img src="https://img.shields.io/badge/Lean-4.36.0--rc2-6b4fbb" alt="Lean 4">
<img src="https://img.shields.io/badge/python-3.12%20%7C%203.13-3776ab" alt="Python">
<a href="https://github.com/gai-mua/gai-mua-math/actions/workflows/ci.yml"><img src="https://github.com/gai-mua/gai-mua-math/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
<a href="https://github.com/gai-mua/gai-mua-math/releases/tag/v1.0.0"><img src="https://img.shields.io/badge/release-v1.0.0-brightgreen" alt="Release"></a>
<a href="https://grothendiecklab.com/gai-mua/"><img src="https://img.shields.io/badge/website-demo-informational" alt="Website"></a>
<a href="README.zh-CN.md"><img src="https://img.shields.io/badge/lang-%E7%AE%80%E4%BD%93%E4%B8%AD%E6%96%87-red" alt="简体中文"></a>
</p>

<p align="center"><b>A verification-first engine for recursive mathematical discovery.</b><br>
Every result is decided by the Lean 4 kernel. The engine may propose, search and assemble — it never asks to be trusted.</p>

GAI-MUA Math 1.0 is the engineering realisation of the Grothendieckian Machine, the machine at the centre of the
Grothendieckian Programme. It turns mathematical structure discovery into a checked workflow: typed worlds, a
topos-native kernel, kernel-gated reasoning models, and a record of every step that a third party can replay.

<p align="center"><img src="assets/readme/fig-architecture.png" width="86%" alt="The architecture of GAI-MUA"></p>

## Architecture

The engine is built in four strata, and each one exists to make the next checkable.

- **The mathematical substrate** gives the engine something to compute with: finite presentations of categories,
  algebras and sites at layer L0, and the operations of homological algebra, descent and cohomology defined on them.
- **The topos-native kernel** is a tower of nine layers, L0 to L8: a context site, a cellular sheaf with attention as
  transport along its restrictions, nucleus activation and a descent solver, an obstruction head, an internal logic
  head, and holonomy with change of base. The kernel knows nothing of mathematical worlds; the world system applies
  its operations to mathematical content.
- **The world system and its discovery loop**: typed worlds (GMUS), the calculus of proved methods and the languages
  they generate (GMLS), and the rising-sea loop that turns a certified obstruction into a conjecture, a proof, a
  method, a language and a new world.
- **The meta-layer, M1 to M3**: reflection reads the engine's own failures from its records and returns typed
  meta-obstacles with repair hypotheses; latent ranking orders the tactics the engine may try; generated code is
  confined to an atom language and refused before it is loaded when it leaves it.

Lean 4 is the language in which the theorems the engine produces are formally verified. The kernel decides; the
models propose; the records make both replayable.

## Why GAI-MUA

- **Nothing is trusted that the kernel has not checked.** Proofs, admissions, promotions and world changes all pass
  the same Lean 4 kernel; the reasoning models are proposers, not authorities.
- **Discovery is a workflow, not a prompt.** Obstructions become conjectures, conjectures become proofs, proofs become
  reusable methods and new worlds — each step recorded, signed and replayable.
- **The reasoning is inspectable.** Every goal names the expert that closed it; every run carries its records and
  verdicts; every number of the release is reproducible from the repository.

## How a proof is made

<p align="center"><img src="assets/readme/fig-pipeline.png" width="86%" alt="From statement to checked proof"></p>

A statement enters the engine, is routed through **Topos-MoE**, and leaves as a proof the kernel accepted — or as a
precise obstruction. The built-in decision procedures try first; a whole-proof model writes and repairs a proof; a
step model covers the goals that remain, only where its competence region covers them; the pieces are glued and the
assembled proof is checked. The answer carries the proof, the expert behind every goal, and the kernel's verdicts on
the run.

## Capabilities

| | |
|---|---|
| **Checked proving** | `gaimua prove` returns a kernel-accepted proof, the expert of every goal, and the run's records — or the obstruction where the search stopped |
| **Topos-MoE routing** | experts are open sub-topoi of competence regions; a family is admitted only when its regions cover every goal, and coverage is checked, not scored |
| **Typed worlds** | statements, assumptions, resources and permitted operations are typed objects; a missing construction is a typed record, not a guess |
| **Recursive discovery** | the rising-sea loop turns obstructions into conjectures, proofs, methods, languages and new worlds, each admitted by the kernel |
| **Replayable records** | content-addressed records, SHA-256 pinned inputs, a frozen release and the commands that reproduce every number |
| **Model-agnostic access** | a typed JSON-RPC kernel service and an MCP server: any language model can test ideas against the kernel without holding authority |

## Requirements

- Python 3.12 or 3.13, `uv`, and Lean 4 through `elan`; Linux, macOS, or Windows.
- 8 GB of memory and 12 GB of free disk for the Lean kernel and Mathlib, which are built once.
- Reasoning models, optional: an NVIDIA GPU with 8 GB of memory (24 GB keeps both models resident), 16 GB of free
  disk for the model files, and llama.cpp. Without a GPU the engine runs on the CPU and still checks every proof.

## Install

```sh
# the Lean kernel (once): Lean v4.36.0-rc2 and Mathlib at the pinned commit
cd lean && lake exe cache get && lake build gaimua-kernel
# the package
cd .. && uv sync --frozen
uv run gaimua doctor              # what this machine can run, and the execution mode chosen for it
uv run gaimua models pull         # optional: the reasoning models (16 GB), each checked by SHA-256
```

`gaimua doctor` inspects the machine and selects the execution mode automatically — CPU only, an 8 GB GPU (the two
reasoning models run one after the other), or a 24 GB GPU (both stay resident) — and reports every check with the
remedy for each that fails. Model files go to `GAIMUA_MODELS` (default `~/.cache/gaimua/models`); llama.cpp's
`llama-server` is found through `GAIMUA_LLAMA_SERVER` or the `PATH`.

## Quick start

```sh
uv run gaimua prove "∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), i) * 2 = n * (n + 1)" --open Finset
```

The command prints the proof the kernel accepted, the expert behind every goal, and the records of the run. The
statement is routed through Topos-MoE (Chapter 35 of the specification; `src/gaimua/discover/moe.py`); the experts
and their competence regions are declared in `src/gaimua/discover/experts.json` and admitted by the kernel.

## Use from a language model (MCP)

`gaimua mcp-serve --prove` serves the kernel and the engine to any MCP client over standard input and output:
`lean_check`, `lean_step`, `lean_resolve`, `lean_premises` and `prove`. The server is read-only with respect to the
engine's records and signing authority: a model can test any idea against the kernel, but cannot admit, sign or
promote a result. Configurations for Claude Desktop, Cursor and a generic client are in `examples/`.

## What is in this repository

| Path | Contents |
|---|---|
| `src/` | the Python package: orchestration, experts, records, signing, evaluation |
| `tests/` | the test suite, with the requirement identifiers it checks |
| `lean/` | the Lean 4 development: the trusted kernel, the library, the audit and the vectors |
| `tools/` | `sw_check.sh`, the axiom gate, the traceability matrix |
| `reproduce/` | the three drivers: the recorded run, the ablation, the results record |
| `docs/paper/` | the paper's supplement: every anchor with its axiom closure, and the run proof |
| `campaigns/` | the frozen campaign task sets |
| `research/` | the research notes of the discovery library |
| `data/` | the frozen inputs the gates and drivers read |
| `vectors/` | the canonical and record vectors shared by Lean and Python |
| `archive/` | the archived records the results driver compares against |

## Reproducibility

Every number of the paper is produced by a command in this repository, and every input is pinned.

```sh
bash tools/sw_check.sh                    # tests, Lean build + axiom audit, shared vectors, traceability
uv run --frozen python -B reproduce/recorded_run.py   # the run of the paper (needs the models)
uv run --frozen python -B reproduce/ablation.py       # the four configurations of the ablation
uv run --frozen python -B reproduce/results.py        # writes out/software/RESULTS-v1.0.0.json
```

The records are written to `out/software/`; the paper's Appendix A prints the same commands.

## Scope of version 1.0.0

- Every proof the engine returns has been checked by the Lean 4 kernel; the models are proposers only.
- The engine trains no model. The reasoning models are used under their own licences and are not redistributed.
- Version 1.0.0 does not ship a hosted API server, a Docker image, or a PyPI release; these are planned for 1.0.x.
- The specification is the contract; where it and the code disagree, the specification is the unit of accountability.

## Authorship and the use of AI

WiseMotif.ai is an AI-native company, and the work reported here was carried out throughout with AI assistance,
including the GAI-MUA engine itself. The architecture, the ideas and the theory of the engine originate with the
author, who is responsible for the work. The work is protected by copyright.

## Documentation

| | |
|---|---|
| **Paper** | *GAI-MUA Math: A Topos-Native Engine for Recursive Mathematical Discovery* — doi:[10.5281/zenodo.24745118](https://doi.org/10.5281/zenodo.24745118) |
| **Specification** | *GAI-MUA: The Engineering Specification*, version 1.0.0 — doi:[10.5281/zenodo.24745109](https://doi.org/10.5281/zenodo.24745109) |
| **Website** | [grothendiecklab.com/gai-mua](https://grothendiecklab.com/gai-mua/) |
| **Reproduction** | every number of the release: `bash tools/sw_check.sh` and the drivers in `reproduce/` (Appendix A of the paper) |

## Citation

```bibtex
@misc{liu2026gaimuamath,
  title  = {GAI-MUA Math 1.0 (Topos-MoE): the engine},
  author = {Liu, Vincent},
  year   = {2026},
  doi    = {10.5281/zenodo.24745089},
  note   = {Version 1.0.0}
}
```

## Licence

Apache License 2.0 (`LICENSE`). The reasoning models are used under their own licences (`NOTICE`).
