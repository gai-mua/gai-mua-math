"""The skeleton-transfer benchmark (M2.6, acceptance A5): frozen and preregistered now, reported at M4.

The benchmark asks whether the engine, given the skeleton library and a target statement, assembles a
kernel-checked instance of the right skeleton for theorems it has never been shown. The held-out instances are
classical theorems that no historical instance, registry entry or test of the library uses; for each, the
manifest fixes the family whose skeleton proves it, the target world, a Lean statement and the criteria of success.
The arms are the pure-symbolic tier only (V1); a model-assisted tier is added at M3.5, reported separately at equal
resources (Chapter 86).

The manifest is identified by its JCS digest under `GAI-MUA/JCS/MANIFEST/v1` (schema
`gaimua.skeleton-transfer-benchmark/v1`); `check_frozen` refuses a manifest that changed after freezing, and the
gate "skeleton-transfer benchmark frozen" compares the digest with the preregistration record
(`work/eval/skeleton-transfer-v1.prereg.json`). Nothing is run at M2.6.
"""

from __future__ import annotations

from typing import Any, Final

from gaimua.canon import frame, jcs
from gaimua.trace import implements

DOMAIN: Final = "GAI-MUA/JCS/MANIFEST/v1"
SCHEMA: Final = "gaimua.skeleton-transfer-benchmark/v1"

HELD_OUT: Final = (
    {
        "id": "STB-01",
        "family": "AuxFunction",
        "theorem": "Chevalley-Warning for one equation over a prime field",
        "world": "finite-field-affine-space",
        "statement": "forall (p : Nat) [Fact p.Prime] (n : Nat) (f : MvPolynomial (Fin n) (ZMod p)), "
        "f.totalDegree < n -> p ∣ Fintype.card {x : Fin n -> ZMod p // MvPolynomial.eval x f = 0}",  # noqa: RUF001
        "source": "[Ext:Chevalley1935]",
    },
    {
        "id": "STB-02",
        "family": "AuxFunction",
        "theorem": "a nonzero polynomial of degree d over a field has at most d roots",
        "world": "polynomials-over-a-field",
        "statement": "forall (K : Type) [Field K] (P : Polynomial K), P ≠ 0 -> P.roots.card <= P.natDegree",
        "source": "[Ext:Lang2002]",
    },
    {
        "id": "STB-03",
        "family": "Amplify",
        "theorem": "a nonnegative real whose powers are bounded by 2^n + 1 is at most 2",
        "world": "real-numbers",
        "statement": "forall x : Real, 0 <= x -> (forall n : Nat, 1 <= n -> x ^ n <= 2 ^ n + 1) -> x <= 2",
        "source": "[Ext:Tao2008]",
    },
    {
        "id": "STB-04",
        "family": "Amplify",
        "theorem": "polynomial growth of the powers forces modulus at most one (a variant with a growing constant)",
        "world": "real-numbers",
        "statement": "forall x : Real, (forall n : Nat, |x| ^ n <= (n + 1) ^ 2) -> |x| <= 1",
        "source": "[Ext:Tao2008]",
    },
    {
        "id": "STB-05",
        "family": "Positivity",
        "theorem": "the arithmetic-geometric mean inequality for two reals",
        "world": "real-numbers",
        "statement": "forall (x y : Real), x * y <= (x ^ 2 + y ^ 2) / 2",
        "source": "[Ext:Steele2004]",
    },
    {
        "id": "STB-06",
        "family": "Positivity",
        "theorem": "the square of a sum of three reals is at most three times the sum of their squares",
        "world": "real-finite-sums",
        "statement": "forall (a b c : Real), (a + b + c) ^ 2 <= 3 * (a ^ 2 + b ^ 2 + c ^ 2)",
        "source": "[Ext:Steele2004]",
    },
    {
        "id": "STB-07",
        "family": "Bootstrap",
        "theorem": "the iterates of x -> (x + 2/x)/2 from 2 converge to a fixed point between 1 and 2",
        "world": "real-line",
        "statement": "exists L : Real, 1 <= L ∧ L <= 2 ∧ L = (L + 2 / L) / 2",
        "source": "[Ext:Picard1890]",
    },
    {
        "id": "STB-08",
        "family": "Bootstrap",
        "theorem": "a continuous function bounded by A + u^2/(16A) on [0, 1] with u(0) <= A stays below 2A",
        "world": "real-line",
        "statement": "forall (u : Real -> Real) (A : Real), 0 < A -> ContinuousOn u (Set.Icc 0 1) -> u 0 <= A -> "
        "(forall t ∈ Set.Icc (0 : Real) 1, u t <= A + u t ^ 2 / (16 * A)) -> "
        "forall t ∈ Set.Icc (0 : Real) 1, u t <= 2 * A",
        "source": "[Ext:Tao2006]",
    },
)

MANIFEST: Final = {
    "benchmark": "skeleton-transfer-v1",
    "question": "given the skeleton library and a target statement, does the engine assemble a kernel-checked instance "
    "of the skeleton of the stated family for a theorem it has never been shown?",
    "held_out": list(HELD_OUT),
    "exclusion_rule": "no held-out statement occurs in a historical instance, a registry entry, a catalogue entry or "
    "a test of the library at freezing time, and none is a theorem of the library restated (checked textually by the "
    "gate and by reading at freezing; STB-04 needs a variant of the amplification skeleton with a growing constant "
    "and is expected to fail with the V1 library)",
    "criteria": [
        "success: the kernel accepts a statement equal to the frozen one, proved by applying the soundness "
        "metatheorem of a skeleton of the stated family, with axioms within propext, Classical.choice, Quot.sound",
        "a proof that does not pass through the skeleton of the stated family counts as solved-without-transfer, "
        "reported separately, not as success",
        "an instance with a literature certificate counts as conditional and is reported separately",
    ],
    "arms": [{"tier": "pure-symbolic", "proposer": "substitute search of ring R2 and the V1 symbolic tactics"}],
    "budget": {"wall_seconds_per_instance": 600, "kernel_checks_per_instance": 64, "heartbeats_per_check": 2000000},
    "metric": "number of successes out of the held-out instances, with a 95% Wilson interval; every failure kept "
    "with its role gaps",
    "report_at": "M4",
    "status_of_results": "measurable grade M; no claim of novelty",
}


def digest(manifest: dict[str, Any]) -> str:
    """The identity of a manifest: its JCS digest (the `digest` field itself excluded)."""
    body = {k: v for k, v in manifest.items() if k != "digest"}
    return frame.digest(DOMAIN, SCHEMA, b"", frame.JCS, jcs.canonical_bytes(body)).hex


@implements("GM-MCL-032")
def frozen() -> dict[str, Any]:
    """The manifest with its digest."""
    return {**MANIFEST, "digest": digest(MANIFEST)}


@implements("GM-MCL-032")
def check_frozen(manifest: dict[str, Any], recorded: str) -> None:
    """Refuse a manifest whose digest is not the one recorded at preregistration."""
    if manifest.get("digest") != digest(manifest) or manifest["digest"] != recorded:
        raise ValueError("the skeleton-transfer benchmark changed after preregistration")
