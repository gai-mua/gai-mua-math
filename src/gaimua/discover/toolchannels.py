"""Channels made from the tools humans invented for the standard conjectures (plan v19.1 U2, D82): engine-general.

Each channel is backed by a literature card (`work/m5/litcards/CARDS.json`) or a kernel lemma
(`GaiMua.Research.StandardConjectures.ToolLemmas`). It acts only after evaluating every hypothesis of its card on the
world's profile; when a hypothesis fails it returns `nothing` with an **applicability certificate** naming the failed
hypotheses and the profile values. No channel writes a value whose reason is not knowledge (Lit, L-ext, E).

* `am-parity` — Ancona–Marmora: s₋ ≡ 0 mod 4 on algebraic classes (abelian varieties, products of K3 surfaces, with
  a CM lift); with `pos_of_mod4`, a block of rank ≤ 3 and positive discriminant is definite.
* `ancona-compare` — the place-by-place comparison of q with a form q̃ built on a CM lift: needs a CM lift; where only
  a CM *candidate* exists (statistical, `ordinary.cm_search`) it names the conjecture that would decide.
* `derived-D` — Tabuada: D and C⁺ move along derived equivalences; the channel refuses positivity leaves (gate L6:
  a derived equivalence does not carry the Hodge-type sign).
* `mukai-isometry` — a sign-tracked isometry of lattices (a correspondence with ⟨Γx, Γy⟩ = σ⟨x, y⟩) moves a
  positivity leaf of codimension 2 to codimension 1, where the Hodge index theorem decides. Evidence required: equal
  rank and signature after the twist σ, and the card of the correspondence.
* `compact-gram` — `definite_of_irreducible`: on a block where a group of correspondences acts irreducibly through
  a compact group, an invariant form is unique up to a scalar, so one computed value fixes the sign.
* `llv-block` — the total Lie algebra (`liealg`) cuts the middle cohomology into isotypic blocks; a block of rank
  ≤ 3 goes to the local–global calculus. With g_tot = sl₂ there is nothing to cut, and the channel says so.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from gaimua.discover.channels import Channel, register
from gaimua.discover.knowledge import Leaf

ROOT = Path(__file__).resolve().parents[4]
CARDS_FILE = ROOT / "work" / "m5" / "litcards" / "CARDS.json"
_CARDS: dict[str, dict[str, Any]] = {}


def cards() -> dict[str, dict[str, Any]]:
    if not _CARDS:
        for c in json.loads(CARDS_FILE.read_text("utf-8"))["cards"]:
            _CARDS[c["id"]] = c
    return _CARDS


def check(card_id: str, profile: dict[str, Any]) -> dict[str, Any]:
    """Evaluate a card's hypotheses on a profile: the failed ones, and the ones the profile does not know."""
    c = cards()[card_id]
    failed, unknown = [], []
    for k, want in c["hypotheses"].items():
        if k == "kind_in":
            have = profile.get("kind")
            if have is None:
                unknown.append(k)
            elif have not in want:
                failed.append({"hypothesis": "kind", "want": want, "have": have})
            continue
        if k not in profile:
            unknown.append(k)
            continue
        have = profile[k]
        ok = (have == want) or (want == "any" and have not in (None, False, "none"))
        if not ok:
            failed.append({"hypothesis": k, "want": want, "have": have})
    return {
        "card": card_id,
        "status": c["status"],
        "applies": not failed and not unknown,
        "failed": failed,
        "unknown": unknown,
    }


def _cert(chk: dict[str, Any], extra: str = "") -> dict[str, Any]:
    return {
        "nothing": f"not applicable: card {chk['card']} — failed {chk['failed']}, unknown {chk['unknown']}"
        + (f"; {extra}" if extra else ""),
        "certificate": chk,
    }


def _profile(ctx: dict[str, Any]) -> dict[str, Any]:
    return dict(ctx.get("profile") or {})


# ---------------------------------------------------------------------------------------------- channels


def _am_parity(leaf: Leaf, ctx: dict[str, Any]) -> dict[str, Any]:
    pr = _profile(ctx)
    chk = check("LIT-AM25", pr)
    if not chk["applies"]:
        return _cert(chk)
    r, disc = pr.get("block_rank"), pr.get("block_disc_positive")
    if r is not None and r <= 3 and disc:
        return {
            "decided": 1,
            "status": "Lit",
            "reason": "Ancona–Marmora (CMH 2025): s₋ ≡ 0 mod 4; ToolLemmas.pos_of_mod4 (rank ≤ 3, positive "
            "discriminant) gives s₋ = 0",
        }
    return {
        "nothing": f"card applies, but the block has rank {r} and positive discriminant {disc}: s₋ mod 4 does not "
        "fix the sign",
        "certificate": chk,
    }


def _ancona_compare(leaf: Leaf, ctx: dict[str, Any]) -> dict[str, Any]:
    pr = _profile(ctx)
    if pr.get("cm_lift") == "proved":
        chk = check("LIT-ANCONA21", pr)
        if chk["applies"]:
            return {"decided": 1, "status": "Lit", "reason": "Ancona (Invent. Math. 2021), rank-2 motives"}
        return _cert(chk, "a CM lift exists, but the comparison theorem is stated for abelian fourfolds only")
    if pr.get("cm_lift") == "candidate":
        return {
            "nothing": "a CM-lift candidate exists (" + str(pr.get("cm_evidence", "")) + "); no theorem compares q "
            "with a CM form for this kind of world. The conjecture that would decide: C-AM-EXT (the "
            "Ancona–Marmora Hilbert-symbol rule for motives with CM by an abelian-type lift)",
            "conjecture": "C-AM-EXT",
            "certificate": {"cm_lift": "candidate", "kind": pr.get("kind")},
        }
    return {
        "nothing": "no CM lift known (" + str(pr.get("cm_evidence", "searched: none")) + ")",
        "certificate": {"cm_lift": pr.get("cm_lift", "none")},
    }


def _derived_d(leaf: Leaf, ctx: dict[str, Any]) -> dict[str, Any]:
    pr = _profile(ctx)
    if leaf.kind.startswith("positivity"):
        return {
            "nothing": "gate L6: a derived equivalence carries D and C⁺, not the Hodge-type sign (Tabuada's theorem "
            "is about C⁺ and D)",
            "certificate": {"refused": "positivity"},
        }
    chk = check("LIT-TABUADA", pr)
    if not chk["applies"]:
        return _cert(chk)
    other = pr.get("derived_partner_D")
    if other is True:
        return {
            "decided": True,
            "status": "Lit",
            "reason": "Tabuada: D is invariant under derived equivalence; D holds on the partner",
        }
    return {"nothing": "derived partner known, but D is not known on it", "certificate": chk}


def _mukai(leaf: Leaf, ctx: dict[str, Any]) -> dict[str, Any]:
    pr = _profile(ctx)
    br = pr.get("bridge")
    if not br:
        return {
            "nothing": "no correspondence with a sign-tracked isometry is known for this world",
            "certificate": {"bridge": None},
        }
    chk = check(br["card"], {**pr, **br.get("profile_for_card", {})})
    if not chk["applies"]:
        return _cert(
            chk,
            "the correspondence is stated in characteristic 0; its specialisation needs good reduction of both sides"
            if any(f["hypothesis"] == "char" for f in chk["failed"])
            else "",
        )
    a, b = br["source_lattice"], br["target_lattice"]
    s = br["twist"]
    sig_t = (b["signature"][0], b["signature"][1]) if s > 0 else (b["signature"][1], b["signature"][0])
    if a["rank"] != b["rank"] or tuple(a["signature"]) != sig_t:
        return {"nothing": f"isometry evidence fails: source {a}, target {b}, twist {s}", "certificate": br}
    return {
        "decided": 1,
        "status": "Lit" if chk["status"] == "Lit" else "L-ext",
        "reason": f"{br['card']}: H⁴ vanishing ≅ H²_prim(target)(twist {s}); on algebraic classes the sign is the "
        f"Hodge index theorem on the target (LIT-HODGE-INDEX); ranks {a['rank']}, signatures "
        f"{a['signature']} ↔ {b['signature']}",
    }


def _compact_gram(leaf: Leaf, ctx: dict[str, Any]) -> dict[str, Any]:
    pr = _profile(ctx)
    ca = pr.get("compact_action")
    if not ca:
        return {
            "nothing": "no group of correspondences acting through a compact group of infinite order on the block "
            "(on a Tate block Frobenius has finite order)",
            "certificate": {"compact_action": None},
        }
    if not ca.get("irreducible"):
        return {
            "nothing": "the compact action is not irreducible on the block: the invariant forms are not unique",
            "certificate": ca,
        }
    v = ca.get("one_value")
    if v is None or v == 0:
        return {"nothing": "no computed nonzero value of the form on the block", "certificate": ca}
    return {
        "decided": 1 if v > 0 else -1,
        "status": "E",
        "reason": f"ToolLemmas.definite_of_irreducible: {ca['group']} acts irreducibly on the block "
        f"({ca['evidence']}); one value {v} fixes the sign",
    }


def _llv_block(leaf: Leaf, ctx: dict[str, Any]) -> dict[str, Any]:
    pr = _profile(ctx)
    llv = pr.get("llv")
    if not llv:
        return {"nothing": "no ring data for the world", "certificate": {"llv": None}}
    if llv.get("dim") == 3:
        return {
            "nothing": "g_tot = sl₂ (b₂ = 1): no symmetry beyond Lefschetz; the block is not cut",
            "certificate": {"dim": 3, "type": llv.get("type")},
        }
    blocks = [b["dim"] for b in llv.get("g0_on_middle", [])]
    return {
        "split": blocks,
        "reason": f"g_tot = {llv.get('real_form') or llv.get('type')}; H^d splits under g₀ into "
        f"blocks of dimensions {blocks}",
    }


def register_all() -> None:
    pos = lambda lf, c: lf.kind.startswith("positivity")  # noqa: E731
    register(Channel("am-parity", pos, _am_parity, 1.0, "toolchannels"))
    register(Channel("ancona-compare", pos, _ancona_compare, 1.2, "toolchannels"))
    register(
        Channel(
            "derived-D",
            lambda lf, c: lf.kind in ("D", "C+") or lf.kind.startswith("positivity"),
            _derived_d,
            0.8,
            "toolchannels",
        )
    )
    register(Channel("mukai-isometry", pos, _mukai, 1.1, "toolchannels"))
    register(Channel("compact-gram", pos, _compact_gram, 1.3, "toolchannels"))
    register(Channel("llv-block", pos, _llv_block, 0.7, "toolchannels"))


IDS = ("am-parity", "ancona-compare", "derived-D", "mukai-isometry", "compact-gram", "llv-block")
RUN = {
    "am-parity": _am_parity,
    "ancona-compare": _ancona_compare,
    "derived-D": _derived_d,
    "mukai-isometry": _mukai,
    "compact-gram": _compact_gram,
    "llv-block": _llv_block,
}

__all__ = ["IDS", "RUN", "cards", "check", "register_all"]
