"""The capability registry of the engine (plan v13.1, D70–D71): what is general and what is specific to T3.

T3 is the target function, but many capabilities built for it are general. Any mathematical discovery that meets the
same kind of obstruction can call them. Each capability has one of three tiers:

* **engine-general** — part of the engine's general discovery loop (RSL) or of the Topos kernel. These do not
  mention the problem: they are judgments on forms, matrices, blocks, families, obstructions and worlds. A new profile
  (another summit) calls them unchanged.
* **domain-library** — reusable mathematics for a field: quadratic forms, Shimura special fibres, Satake calculus,
  root systems, intersection theory. They are written for T3 but stated in their own terms, and any profile in the
  same field can call them.
* **T3-specific** — the T3 profile itself: its ONF fields, triage table, benchmark and catalogue world types.

`registry()` lists them with their modules (engine) and Lean names (kernel). `check()` verifies that every listed
module imports and every Lean name occurs in the library. It is the input of the specification backfill
(KERNEL-WORLDS §38).
"""

from __future__ import annotations

import importlib
from pathlib import Path
from typing import Any

from gaimua.trace import implements

R = "GaiMua.Research.StandardConjectures."
TIERS = ("engine-general", "domain-library", "T3-specific")

REGISTRY: list[dict[str, Any]] = [
    # ---- engine-general: the loop (RSL core) and the kernel judgments
    {
        "id": "RSL-core",
        "tier": "engine-general",
        "layer": "TRE (Tide)",
        "module": "gaimua.discover.rsl",
        "lean": [],
        "use": "ONF, Operator, Profile, Tide (① → ⑧ iterated), rising-sea events, history replay",
    },
    {
        "id": "L2-selfadjoint-orth",
        "tier": "engine-general",
        "layer": "L2",
        "module": None,
        "lean": [R + "RSLKernel.selfadjoint_orth"],
        "use": "couplings between isotypic blocks vanish",
    },
    {
        "id": "L4-psd-det",
        "tier": "engine-general",
        "layer": "L4",
        "module": None,
        "lean": [R + "RSLKernel.pd_of_psd_det"],
        "use": "semidefinite + nondegenerate ⇒ definite",
    },
    {
        "id": "L4-chamber",
        "tier": "engine-general",
        "layer": "L3/L4",
        "module": "gaimua.discover.chamber",
        "lean": [R + "RSLKernel.chamber_pos"],
        "use": "positivity propagates across a connected chamber of the det "
        "divisor (any continuous family of symmetric matrices)",
    },
    {
        "id": "L4-gram-complete",
        "tier": "engine-general",
        "layer": "L4",
        "module": "gaimua.discover.ugp",
        "lean": [R + "RSLKernel.gram_complete"],
        "use": "spanning (existence) and definiteness (positivity) from one Gram computation",
    },
    {
        "id": "L4-cep",
        "tier": "engine-general",
        "layer": "L4/MoE",
        "module": None,
        "lean": [R + "RSLKernel.cep", R + "ShimuraW8.block_pos_real", R + "ShimuraW8H.pdBlock_pos"],
        "use": "orthogonal blocks with positive-definite witnesses ⇒ positive",
    },
    {
        "id": "L4-ugp",
        "tier": "engine-general",
        "layer": "L1/L4",
        "module": "gaimua.discover.ugp",
        "lean": [R + "ShimuraW8E.gram_pos", R + "TLGram.congr_signs", R + "TLGram.tensor_pos"],
        "use": "unitary Gram realization ⇒ definite; diagonal congruence; tensor with a counting form",
    },
    {
        "id": "L4-congruence",
        "tier": "engine-general",
        "layer": "L4",
        "module": None,
        "lean": [R + "ShimuraW8E.cycle_congruence"],
        "use": "cycle products of length ≤ 3 determine a symmetric matrix up to diagonal signs",
    },
    {
        "id": "L3-local-sign",
        "tier": "engine-general",
        "layer": "L3",
        "module": "gaimua.discover.witt",
        "lean": [R + "SpinorTate.pos_of_local_squares", R + "SpinorTate.sign_by_square_class"],
        "use": "the sign of a rational from its square classes mod large primes (Dirichlet)",
    },
    {
        "id": "L7-spinor-transport",
        "tier": "engine-general",
        "layer": "L7",
        "module": "gaimua.discover.witt",
        "lean": [R + "SpinorTate.spinor_transport", R + "SpinorTate.refl_wall", R + "SpinorTate.odd_pow_of_sq_one"],
        "use": "a homomorphism trivial on reflections is constant on monodromy classes",
    },
    {
        "id": "L8-sqrt-transfer",
        "tier": "engine-general",
        "layer": "L8",
        "module": None,
        "lean": [R + "AbelianTransfer.sqrt_transfer", R + "FiberCompare.fiber_compare"],
        "use": "positivity transfer along a correspondence with positive spectrum; comparison of two realizations",
    },
    {
        "id": "L5-indeterminacy",
        "tier": "engine-general",
        "layer": "L5",
        "module": "gaimua.discover.indet",
        "lean": [],
        "use": "the minimal missing datum of a residual (Milnor invariants e_n at places)",
    },
    {
        "id": "E42-ldl-cert",
        "tier": "engine-general",
        "layer": "K2/Lean",
        "module": None,
        "lean": [],
        "tool": "tools/m5_ldlcert.py",
        "use": "symbolic LDL → Lean certificate for parametric Gram matrices",
    },
    {
        "id": "E27-robust",
        "tier": "engine-general",
        "layer": "catalogue",
        "module": None,
        "lean": [],
        "tool": "tools/m5_robust.py",
        "use": "single points of failure on unrefereed inputs",
    },
    {
        "id": "E44-litmon",
        "tier": "engine-general",
        "layer": "GMLS",
        "module": None,
        "lean": [],
        "tool": "tools/m5_litmon.py",
        "use": "watching the literature for inputs the catalogue waits on",
    },
    {
        "id": "E29-dm-calculus",
        "tier": "engine-general",
        "layer": "L0/L1",
        "module": "gaimua.discover.dmcalc",
        "lean": [],
        "use": "blow-up / projective bundle / Künneth decompositions of realizations",
    },
    {
        "id": "RSL-structure-language",
        "tier": "engine-general",
        "layer": "L5/GMLS",
        "module": "gaimua.discover.structure",
        "lean": [R + "RSLKernel.tl_all_g"],
        "use": "step ④ structure discovery on raw data; step ⑤ contrastive "
        "anti-unification and grounding (D72, emergence gate E53)",
    },
    {
        "id": "E54-attribute-grammar",
        "tier": "engine-general",
        "layer": "L5/GMLS/K5",
        "module": "gaimua.discover.attributes",
        "lean": [],
        "use": "functional × aggregator grammar; separating cover; self-generated negatives (E55)",
    },
    {
        "id": "E56-E59-concepts",
        "tier": "engine-general",
        "layer": "L0/GMLS/TNCA/TRE",
        "module": "gaimua.discover.concepts",
        "lean": [R + "RSLTheory.wall_m1p2", R + "RSLTheory.binary_pd_of_det_pos"],
        "use": "structure atlas, concept lattice, theory generation, world-schema packs, dissolution, gate v2",
    },
    {
        "id": "world-inventor",
        "tier": "engine-general",
        "layer": "TNCA/data worlds",
        "module": "gaimua.discover.inventor",
        "lean": [R + "RSLTheory.bit_by_hasse"],
        "use": "genome operators → data-testable world hypotheses → survivors become worlds (D74)",
    },
    {
        "id": "E63-abduction",
        "tier": "engine-general",
        "layer": "L5/GMLS",
        "module": "gaimua.discover.abduct",
        "lean": [],
        "use": "masked conjunction laws, necessary conditions, sign laws, trace-functional search, block ranks",
    },
    {
        "id": "E68-synthesis",
        "tier": "engine-general",
        "layer": "GMLS",
        "module": "gaimua.discover.synth",
        "lean": [],
        "use": "Lean-library index, retrieval, fragments, statement assembly (no proof synthesis yet)",
    },
    {
        "id": "E71-provenance",
        "tier": "engine-general",
        "layer": "TRE",
        "module": "gaimua.discover.provenance",
        "lean": [],
        "use": "source of every creative step; R3 share",
    },
    {
        "id": "E79-seeds",
        "tier": "engine-general",
        "layer": "GMLS",
        "module": "gaimua.discover.seeds",
        "lean": [],
        "tool": "tools/m5_nohardcode.py",
        "use": "seed registry (provenance, role, mask); G-NH no-hard-coding gate",
    },
    {
        "id": "E81-knowledge",
        "tier": "engine-general",
        "layer": "L3/L4/L5",
        "module": "gaimua.discover.knowledge",
        "lean": [],
        "use": "leaves, constraints, models, residual entropy, transport detection, relation discovery",
    },
    {
        "id": "E82-vocab",
        "tier": "engine-general",
        "layer": "L5/GMLS",
        "module": "gaimua.discover.vocab",
        "lean": [],
        "use": "typed vocabulary grammar: laws, sign laws, functionals, set laws, Möbius maps (no hand feature list)",
    },
    {
        "id": "E83-moves",
        "tier": "engine-general",
        "layer": "L8/GMLS",
        "module": "gaimua.discover.moves",
        "lean": [],
        "use": "bridge mining from Lean statements (shape n-grams), retrieval, failure transformer, trace compression",
    },
    {
        "id": "E84-channels",
        "tier": "engine-general",
        "layer": "Topos-MoE",
        "module": "gaimua.discover.channels",
        "lean": [],
        "use": "channel registry and acquisition (decided / residual certificate / nothing)",
    },
    {
        "id": "E85-strategist",
        "tier": "engine-general",
        "layer": "TRE (RSL v3)",
        "module": "gaimua.discover.strategist",
        "lean": [],
        "use": "dynamic reasoning chain: value-guided choice of decompose / acquire / lemma, stagnation",
    },
    {
        "id": "E86-proofsynth",
        "tier": "engine-general",
        "layer": "R2/R3",
        "module": "gaimua.discover.proofsynth",
        "lean": [],
        "use": "masked regeneration: closers, transfer, step search with the local model (proofsearch)",
    },
    {
        "id": "E86-proofsearch",
        "tier": "engine-general",
        "layer": "R2/R3",
        "module": "gaimua.discover.proofsearch",
        "lean": [],
        "use": "kernel pool + premise proposer + BFS-Prover-V2-7B (hybrid) session",
    },
    {
        "id": "E86-declindex",
        "tier": "engine-general",
        "layer": "R2",
        "module": "gaimua.discover.declindex",
        "lean": [],
        "use": "environment-restricted declaration index and retrieval proposer (rw / apply / exact / simp)",
    },
    {
        "id": "E87-propagate",
        "tier": "engine-general",
        "layer": "L7/TNCA",
        "module": "gaimua.discover.propagate",
        "lean": [],
        "use": "invariant invention on decided members + constancy bridge + propagation (S8)",
    },
    {
        "id": "M-meta",
        "tier": "engine-general",
        "layer": "meta (above TRE)",
        "module": "gaimua.discover.meta",
        "lean": [],
        "use": "M1 reflection (templates, contrastive and latency causes, termination audits, verified "
        "interventions), M2 fit, M3 typed synthesis, tactic library learning, seed replacement",
    },
    {
        "id": "M-latent",
        "tier": "engine-general",
        "layer": "meta (M2)",
        "module": "gaimua.discover.latent",
        "lean": [],
        "use": "recurrent value model over research states (ranks atoms, never decides)",
    },
    {
        "id": "X0-masked",
        "tier": "engine-general",
        "layer": "R1 environment",
        "module": "gaimua.discover.masked",
        "lean": [],
        "use": "masked environments compiled as prefix modules (no inlined predecessors)",
    },
    {
        "id": "X1-genmodel",
        "tier": "engine-general",
        "layer": "R3 generators",
        "module": "gaimua.discover.genmodel",
        "lean": [],
        "use": "local generators G-proof (Goedel-Prover-V2-8B) and G-code (Qwen2.5-Coder-7B), D80",
    },
    {
        "id": "X1-wholeproof",
        "tier": "engine-general",
        "layer": "R2/R3",
        "module": "gaimua.discover.wholeproof",
        "lean": [],
        "use": "retrieval-augmented whole-proof generation with kernel feedback",
    },
    {
        "id": "X2-codegen",
        "tier": "engine-general",
        "layer": "meta (M3)",
        "module": "gaimua.discover.codegen",
        "lean": [],
        "use": "atom DSL and code gate: G-code repairs from M1 meta-obstacles, admitted by replayed tests",
    },
    {
        "id": "X2-autoatoms",
        "tier": "engine-general",
        "layer": "meta (M3)",
        "module": "gaimua.discover.autoatoms",
        "lean": [],
        "use": "execution-inferred atom signatures and grounded synthesis",
    },
    # ---- domain libraries (reusable in their fields)
    {
        "id": "quadratic-forms",
        "tier": "domain-library",
        "layer": "L3",
        "module": "gaimua.discover.witt",
        "lean": [R + "SpinorTate.type11_tate", R + "RankOneTate.rank_one_tate"],
        "use": "Witt / L-theory calculus: discriminant, Hasse, spinor norm, Wu / van der Blij, s₋ mod 4",
    },
    {
        "id": "temperley-lieb",
        "tier": "domain-library",
        "layer": "K5",
        "module": "gaimua.discover.tlgram",
        "lean": [R + "TLGram.tl4_pos", R + "RSLKernel.tl_all_g"],
        "use": "periodic TL link states and Gram matrices",
    },
    {
        "id": "satake-hecke",
        "tier": "domain-library",
        "layer": "L3/K5",
        "module": "gaimua.discover.satake",
        "lean": [R + "ShimuraW8.unitary_sign"],
        "use": "U(1, 2r) Satake / Hecke calculus",
    },
    {
        "id": "satake-unitarity",
        "tier": "domain-library",
        "layer": "L1",
        "module": "gaimua.discover.unitarity",
        "lean": [R + "ShimuraW8H.so_series_pos"],
        "use": "singlet realization; PSO(2, 2m) eigenvalues",
    },
    {
        "id": "shimura-worlds",
        "tier": "domain-library",
        "layer": "TNCA",
        "module": "gaimua.discover.shimura",
        "lean": [
            R + "ShimuraW8.w8a_pos",
            R + "ShimuraW8E.w8a_cycles_pos",
            R + "ShimuraW8E.w8c_pos",
            R + "ShimuraW8H.w8e_pos",
        ],
        "use": "Shimura special fibres with middle-dimensional basic locus",
    },
    {
        "id": "root-systems",
        "tier": "domain-library",
        "layer": "L7/K5",
        "module": "gaimua.discover.weyl",
        "lean": [],
        "use": "Freudenthal multiplicities, Frobenius–Schur indicator, zero weights (Weyl world)",
    },
    {
        "id": "intersection-theory",
        "tier": "domain-library",
        "layer": "K5",
        "module": "gaimua.discover.intersect",
        "lean": [],
        "use": "Chern classes, Hodge numbers, Betti numbers of complete intersections in products",
    },
    {
        "id": "wall-hypergeometric",
        "tier": "domain-library",
        "layer": "K5",
        "module": "gaimua.discover.wallhgm",
        "lean": [],
        "tool": "tools/m5_hypergeo.py",
        "use": "Frobenius data of hypergeometric motives (BCM sums over F_p, F_p², F_p³); Legendre check; wall law",
    },
    {
        "id": "crystal-world",
        "tier": "domain-library",
        "layer": "L3",
        "module": "gaimua.discover.ogus",
        "lean": [R + "RSLTheory.ogus_hasse"],
        "tool": "tools/m5_hgmfam.py",
        "use": "Hodge–Newton test, Ogus local symbol, bad-set localization; multi-family hypergeometric data",
    },
    {
        "id": "lattice-models",
        "tier": "domain-library",
        "layer": "L3",
        "module": "gaimua.discover.latmodels",
        "lean": [],
        "use": "unimodular F-stable local lattice models, invisibility certificates; Beukers–Heckman invariant form",
    },
    {
        "id": "lift-form",
        "tier": "domain-library",
        "layer": "L3/L8",
        "module": "gaimua.discover.liftform",
        "lean": [
            R + "LiftForm.hilbert_split",
            R + "LiftForm.hilbert_ramified",
            R + "WallReduction.bit_iff_complement_neg",
        ],
        "use": "the lift's rational form λS: d(A) by Dirichlet, ε_ℓ(A) = κ_ℓ·η_ℓ, split primes decide",
    },
    {
        "id": "wall-channels",
        "tier": "domain-library",
        "layer": "L3",
        "module": "gaimua.discover.wallchannels",
        "lean": [R + "RSLTheory.ogus_hasse"],
        "use": "place site of a wall point and its channels (Ogus 1979, lattice "
        "split, lattice models, lift form, monomial cycles)",
    },
    {
        "id": "family-transport",
        "tier": "domain-library",
        "layer": "L7/GMLS",
        "module": "gaimua.discover.famtrans",
        "lean": [],
        "use": "generic Tate structures of families and density laws",
    },
    # ---- T3-specific
    # ---- plan v19 / v19.1 (D81, D82)
    {
        "id": "proof-synthesis-v4",
        "tier": "engine-general",
        "layer": "RSL ⑥",
        "module": "gaimua.discover.synth4",
        "lean": [],
        "use": "kernel premises, guarded examples, step-level repair, corrections, subgoal search, cache",
    },
    {
        "id": "tactic-ranking-latent",
        "tier": "engine-general",
        "layer": "meta (M2)",
        "module": "gaimua.discover.tacrank",
        "lean": [],
        "use": "labelled proof states; explicit, learned and latent rankings of tactics",
    },
    {
        "id": "total-lie-algebra",
        "tier": "engine-general",
        "layer": "RSL ③ (structure)",
        "module": "gaimua.discover.liealg",
        "lean": [],
        "use": "g_tot of a graded ring: sl2 triples, closure, trace-form signature, roots and Dynkin type, isotypic blocks",
    },
    {
        "id": "wall-ordinarity",
        "tier": "domain-library",
        "layer": "crystals",
        "module": "gaimua.discover.ordinary",
        "lean": [],
        "use": "Newton–Hodge decomposition, height one, CM-point search by wall rates",
    },
    {
        "id": "tool-channels",
        "tier": "domain-library",
        "layer": "channels",
        "module": "gaimua.discover.toolchannels",
        "lean": [],
        "use": "literature-card channels with hypothesis checks: am-parity, ancona-compare, derived-D, "
        "mukai-isometry, compact-gram, llv-block",
    },
    {
        "id": "alien-hodge",
        "tier": "domain-library",
        "layer": "L5 (local-global)",
        "module": "gaimua.discover.ahm",
        "lean": [
            R + "AlienHodge.ahm_T1",
            R + "AlienHodge.ahm_dichotomy",
            R + "AlienHodge.wall_hr_iff_ahc",
            R + "AlienHodge.ahc_of_tate_hr",
            R + "AlienHodge.lambda_of_blocks",
            R + "AlienHodge.asl_hr",
            R + "AlienHodgeII.hr_iff_ahc_local",
            R + "AlienHodgeII.kappa_formula",
            R + "AlienHodgeII.lambda_diag",
            R + "AlienHodgeII.pos_of_blocks",
            R + "AlienHodgeIII.fixed_point_beta",
            R + "AlienHodgeIII.fixed_point_hr",
        ],
        "use": "Alien Hodge Motives: Tate-free wall criterion, wall equivalence with the Alien Hodge condition, kernel "
        "certificates of the local identity at the wall points, block reduction of B",
    },
    {
        "id": "fixed-point-splitting",
        "tier": "engine-general",
        "layer": "L5 (local-global)",
        "module": "gaimua.discover.ahmsym",
        "lean": [
            R + "AlienHodgeIII.fixed_point_beta",
            R + "AlienHodgeNode1.node1_hr",
            R + "AlienHodgeWorlds.world_hr",
            R + "AlienHodgeWorlds.cm_block_pos_ab",
            R + "AlienHodgeWorlds.ogus_bridge_ab",
            R + "AlienHodgePrinciples.rank2_sign_law",
            R + "AlienHodgePrinciples.decide_le3",
            R + "AlienHodgePrinciples.decide_blocks",
            R + "AlienHodgeOverF.anchor_principle",
            R + "AlienHodgeDiscriminant.antipalindromic_neg_one",
            R + "AlienHodgeDiscriminant.rank4_wall_bit",
        ],
        "use": "fixed points of a symmetry of the base: Levelt-rigid σ on the monodromy lattice, its eigenspaces, the "
        "global rational form governing the Tate part, β by the product formula",
    },
    {
        "id": "T3-profile",
        "tier": "T3-specific",
        "layer": "profile",
        "module": "gaimua.discover.rsl_t3",
        "lean": [],
        "use": "ONF fields (m, κ, ρ, e_n), triage table, operators G1/G5+G8/G6/G9/G10/G11/G12, benchmark",
    },
    {
        "id": "T3-universe",
        "tier": "T3-specific",
        "layer": "benchmark",
        "module": "gaimua.discover.universe",
        "lean": [],
        "use": "the universe of hypersurface fourfolds in products of projective spaces",
    },
    {
        "id": "T3-geometric-profile",
        "tier": "T3-specific",
        "layer": "profile",
        "module": "gaimua.discover.geoprofile",
        "lean": [],
        "use": "B2/B3 leaves over the benchmark universe (Lefschetz hyperplane + Kleiman)",
    },
    {
        "id": "T3-catalogue",
        "tier": "T3-specific",
        "layer": "catalogue",
        "module": None,
        "lean": [],
        "packs": [
            "tate-rank-one",
            "tate-corank-one",
            "spinor-tate",
            "shimura-w8",
            "shimura-w8-e",
            "shimura-w8-x",
            "rsl-campaigns",
            "abelian-transfer",
        ],
        "use": "the world types and edges of the two summits",
    },
]


def registry() -> list[dict[str, Any]]:
    return REGISTRY


@implements("GM-MAT-012")
def check(root: Path | None = None) -> dict[str, Any]:
    root = root or Path(__file__).resolve().parents[4]
    lib = root / "work" / "lean" / "GaiMua" / "Research" / "StandardConjectures"
    text = "".join(f.read_text(encoding="utf-8") for f in lib.glob("*.lean"))
    bad = []
    for c in REGISTRY:
        if c.get("tier") not in TIERS:
            bad.append((c["id"], "tier", str(c.get("tier"))))
        if c.get("module"):
            try:
                importlib.import_module(c["module"])
            except Exception as ex:
                bad.append((c["id"], "module", repr(ex)[:80]))
        for name in c.get("lean", []):
            short = name.rsplit(".", 1)[-1]
            if f"theorem {short}" not in text and f"def {short}" not in text:
                bad.append((c["id"], "lean", name))
        if c.get("tool") and not (root / c["tool"]).exists():
            bad.append((c["id"], "tool", c["tool"]))
    tiers: dict[str, int] = {}
    for c in REGISTRY:
        tiers[c["tier"]] = tiers.get(c["tier"], 0) + 1
    return {"capabilities": len(REGISTRY), "tiers": tiers, "bad": bad, "ok": not bad}


__all__ = ["REGISTRY", "check", "registry"]
