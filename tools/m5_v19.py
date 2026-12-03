"""The stage library of plan v19 / v19.1 (D81, D82), run by tools/m5_cycle.py (spec field `"library": "m5_v19"`).

It extends the v18 library (every v18 stage is still available) with:
* `s4_v4` — S4′ with proof synthesis v4 (`discover/synth4.py`): premises from the kernel, examples with a leakage
  guard, step-level repair, corrections; then the step search on the open subgoals only;
and, as they are built, the stages of the engine upgrades U1–U5 and of the latent component v3.
"""

from __future__ import annotations

import json
import random
import sys
import threading
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import m5_v18 as V18  # noqa: E402

RES = V18.RES


def _sha(path: str) -> str:
    import hashlib  # noqa: PLC0415

    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


# ---------------------------------------------------------------------------------------------- S4′ with synthesis v4


def s4_v4(state: dict[str, Any], file: str, targets: list[str] | str, rounds: int = 2, kernels: int = 4,
          n_plan: int = 0, n_direct: int = 3, corrections: int = 2, plan_tokens: int = 3500,
          direct_tokens: int = 1800, search_seconds: float = 120.0, search_expansions: int = 30,
          use_cache: bool = False, guard: float = 0.4, slots: int = 2, n_correct: int = 1
          ) -> tuple[dict[str, Any], bool]:
    from gaimua.attack.search import Budget, Engine, assemble, search  # noqa: PLC0415
    from gaimua.discover import declindex as DI  # noqa: PLC0415
    from gaimua.discover import genmodel as GM  # noqa: PLC0415
    from gaimua.discover import masked as MK  # noqa: PLC0415
    from gaimua.discover import proofsearch as PSE  # noqa: PLC0415
    from gaimua.discover import proofsynth as PS  # noqa: PLC0415
    from gaimua.discover import synth4 as S4  # noqa: PLC0415
    from gaimua.discover import wholeproof as WP  # noqa: PLC0415
    from gaimua.kernel_client import KernelConfig, KernelPool  # noqa: PLC0415

    path = RES / f"{file}.lean"
    lib = PS.library()
    d = {x["name"]: x for x in lib}
    T = [x["name"] for x in lib if x["file"] == file] if targets == "all" else list(targets)
    masked = set(T)
    base_env = ("GaiMua", *V18._imports_of(path))
    env_files = {f.stem for f in DI.reachable(tuple(base_env[1:]))}
    ex = S4.Examples.load([x for x in lib if x["name"] not in masked])
    dropped = ex.guard([d[t]["proof"] for t in T], limit=guard)  # test-harness guard: originals only exclude
    regen: dict[str, str] = {}
    results: dict[str, dict[str, Any]] = {t: {"proved": False, "tried": []} for t in T}
    timeline: list[dict[str, Any]] = []
    pending: dict[str, list[Any]] = {}
    for rnd in range(rounds):
        todo = [t for t in T if not results[t]["proved"]]
        if not todo:
            break
        mods = {t: MK.prefix_module(path, t, masked, regen, f"v19r{rnd}_{i}") for i, t in enumerate(T) if t in todo}
        b = MK.build([m["module"] for m in mods.values()])
        timeline.append({"round": rnd, "step": "build masked modules", "seconds": b["seconds"], "ok": b["ok"]})
        if not b["ok"]:
            timeline.append({"round": rnd, "step": "masked build failed", "tail": b["tail"][-600:]})
            break
        t0 = time.time()
        cfg = KernelConfig(imports=(*base_env, *[m["module"] for m in mods.values()]), start_timeout_s=900,
                           call_timeout_s=600, memory_limit_bytes=12 * 2**30)
        pool = KernelPool(size=kernels, config=cfg)
        pool.start()
        timeline.append({"round": rnd, "step": "kernel pool start", "seconds": round(time.time() - t0, 1)})
        try:
            def call(m: str, p: dict[str, Any]) -> dict[str, Any]:
                return pool.call(m, p).result

            def kcheck(stmt: str, proof: str, opens: list[str]) -> dict[str, Any]:
                o = (call("check", {"statement": stmt, "proof": proof, "heartbeats": 4000000, "opens": opens})
                     .get("outcome") or {})
                return {"tag": o.get("tag"), "detail": str(o.get("detail", ""))[:600]}

            def step_many(stmt: str, prefixes: list[list[str]], opens: list[str]) -> list[dict[str, Any]]:
                reps = pool.map("tactic.step", [{"statement": stmt, "tactics": p or ["skip"], "heartbeats": 400000,
                                                 "opens": opens} for p in prefixes])
                return [r.result.get("outcome", {"tag": "InternalFailure"}) for r in reps]

            def premises(stmt: str, opens: list[str], k: int) -> list[dict[str, Any]]:
                o = call("index.premises", {"statement": stmt, "opens": opens, "k": min(k, 64)}).get("outcome") or {}
                return list((o.get("value") or {}).get("premises") or [])

            def resolve(names: list[str]) -> dict[str, list[str]]:
                o = call("index.resolve", {"names": names[:64]}).get("outcome") or {}
                return dict((o.get("value") or {}).get("candidates") or {})

            tgt: dict[str, dict[str, Any]] = {}
            for t, m in mods.items():
                tgt[t] = {**d[t], "opens": PS.valid_opens([m["namespace"], *d[t]["opens"]], kcheck)}
            idx = DI.build(tuple(base_env[1:]))
            idx = DI.Index(idx.decls + [x for m in mods.values() for x in DI._decls(Path(m["file"]))])  # noqa: SLF001
            files = [RES / f"{x}.lean" for x in env_files if (RES / f"{x}.lean").exists()]
            ctxs = {t: S4.Ctx(kcheck=kcheck, step_many=step_many, premises=premises, resolve=resolve,
                              masked=masked - set(regen), examples=ex) for t in todo}
            # cache and closers (cheap)
            for t in todo:
                st = PS.to_statement(tgt[t]["signature"])
                if use_cache:
                    key = S4.cache_key(st, tgt[t]["opens"], _sha(mods[t]["file"]), ctxs[t].masked)
                    pf = S4.cache_get(key)
                    if pf and kcheck(st, pf, tgt[t]["opens"]).get("tag") == "Success":
                        results[t].update({"proved": True, "by": "cache", "proof": pf, "round": rnd})
                        regen[t] = pf
                        continue
                intro = PS._intro(st, tgt[t]["signature"])  # noqa: SLF001
                for c in PS.CLOSERS:
                    pf = f"by\n  {intro}\n  {c}" if intro != "skip" else f"by {c}"
                    if kcheck(st, pf, tgt[t]["opens"]).get("tag") == "Success":
                        results[t].update({"proved": True, "by": f"closer:{c}", "proof": pf, "round": rnd})
                        regen[t] = pf
                        break
            todo = [t for t in todo if not results[t]["proved"]]
            # phase G: G-proof samples, step-level repair, corrections
            if todo:
                t0 = time.time()
                with GM.Generator("G-proof", parallel=slots, context=16384 * slots) as g:
                    lock = threading.Lock()

                    def work(t: str) -> None:
                        defs = WP.definitions(DI.consts(tgt[t]["signature"]), files + [Path(mods[t]["file"])])
                        r = S4.attempt_g(g, ctxs[t], tgt[t], tgt[t]["opens"], defs, n_plan=n_plan,
                                         n_direct=n_direct, corrections=corrections, plan_tokens=plan_tokens,
                                         direct_tokens=direct_tokens, decls=idx.decls, n_correct=n_correct)
                        with lock:
                            results[t]["tried"].append({"how": "G-proof v4", "round": rnd,
                                                        **{k: v for k, v in r.items() if k not in ("proof", "pending")}})
                            if r["proved"]:
                                results[t].update({"proved": True, "by": r["by"], "proof": r["proof"], "round": rnd})
                            else:
                                pending[t] = r.get("pending", [])
                    ths = [threading.Thread(target=work, args=(t,)) for t in todo]
                    for th in ths:
                        th.start()
                    for th in ths:
                        th.join()
                    state.setdefault("generator_calls", []).extend(g.calls)
                timeline.append({"round": rnd, "step": "phase G", "seconds": round(time.time() - t0, 1),
                                 "targets": len(todo), "kernel_calls": sum(ctxs[t].calls for t in todo)})
                for t in todo:
                    if results[t]["proved"]:
                        regen[t] = results[t]["proof"]
            todo = [t for t in todo if not results[t]["proved"]]
            # phase S: the step search on the open subgoals only
            if todo:
                t0 = time.time()
                ret = DI.RetrievalProposer(idx, masked - set(regen))
                with PSE.session(use_model=True, retrieval=ret, pool=pool) as (_kc, _sf, info):
                    lock = threading.Lock()

                    def sub_search(opens: list[str]) -> Any:
                        def run(stmt: str, start: list[str]) -> list[str] | None:
                            def sm(s: str, prefixes: list[list[str]]) -> list[dict[str, Any]]:
                                return step_many(s, prefixes, opens)
                            eng = Engine(info["propose"], sm, lambda s, p: {"tag": "Success"})
                            att = search(stmt, eng, Budget(expansions=search_expansions, kernel_calls=600,
                                                           seconds=search_seconds, width=8), start=tuple(start))
                            if att.outcome != "Success":
                                return None
                            head = assemble(list(start))
                            tail = att.proof[len(head):].strip("\n")
                            lines = [ln[2:] if ln.startswith("  ") else ln for ln in tail.split("\n")]
                            return ["\n".join(lines)] if tail else None
                        return run

                    def work2(t: str) -> None:
                        st = PS.to_statement(tgt[t]["signature"])
                        intro = S4.intro_of(tgt[t]["signature"])
                        reps = pending.get(t) or [S4.Repair([], [{"kind": "rest", "prefix": intro}], False)]
                        out = {"how": "phase S", "round": rnd, "repairs": len(reps), "proved": False}
                        for rep in reps[:2]:
                            rep2 = S4.close_subgoals(ctxs[t], st, tgt[t]["opens"], intro, rep,
                                                     sub_search(tgt[t]["opens"]))
                            pf = S4.finish(ctxs[t], st, tgt[t]["opens"], intro, rep2)
                            if pf:
                                out["proved"] = True
                                with lock:
                                    results[t].update({"proved": True, "by": "G-proof v4 + subgoal search",
                                                       "proof": pf, "round": rnd})
                                break
                            out.setdefault("left", []).append([s.get("header", "rest")[:160] for s in rep2.subgoals])
                        with lock:
                            results[t]["tried"].append(out)
                    ths = [threading.Thread(target=work2, args=(t,)) for t in todo]
                    for th in ths:
                        th.start()
                    for th in ths:
                        th.join()
                timeline.append({"round": rnd, "step": "phase S", "seconds": round(time.time() - t0, 1),
                                 "targets": len(todo)})
                for t in todo:
                    if results[t]["proved"]:
                        regen[t] = results[t]["proof"]
            for t in T:
                if results[t]["proved"] and t in ctxs and results[t].get("by") != "cache":
                    st = PS.to_statement(tgt[t]["signature"])
                    S4.cache_put(S4.cache_key(st, tgt[t]["opens"], _sha(mods[t]["file"]), ctxs[t].masked),
                                 results[t]["proof"])
        finally:
            pool.stop()
    proved = [t for t in T if results[t]["proved"]]
    rec = {"file": file, "targets": T, "proved": proved, "count": f"{len(proved)}/{len(T)}", "timeline": timeline,
           "results": results, "examples_dropped_by_guard": dropped, "cache_used": use_cache}
    state.setdefault("s4", {})[file] = rec
    return rec, True


# ---------------------------------------------------------------------------------------------- U1, U4 (system Python)


def _sys(kind: str, args: dict[str, Any], timeout: int = 3600) -> tuple[dict[str, Any], bool]:
    """Run a numpy computation of this library in the system Python (the engine environment has no numpy)."""
    import shutil  # noqa: PLC0415
    import subprocess  # noqa: PLC0415

    py = shutil.which("python3") or shutil.which("python") or "python"
    r = subprocess.run([py, "-B", str(Path(__file__)), f"--{kind}", json.dumps(args)], capture_output=True, text=True,
                       encoding="utf-8", env=V18._env(), timeout=timeout)  # noqa: SLF001
    if r.returncode != 0:
        return {"error": r.stderr[-2000:]}, False
    return json.loads(r.stdout.strip().splitlines()[-1]), True


LITERATURE_G = {"K3": "so(4,20)", "K3[2]": "so(4,21)", "Kum2": "so(4,5)", "A2": "so(4,4)", "A4": "so(8,8)",
                "A3": "so(6,6)", "cubic4": "A1", "sextic4": "A1"}


def u1_liealg(state: dict[str, Any], rings: list[str] | None = None) -> tuple[dict[str, Any], bool]:
    """U1: total Lie algebras from ring data, compared with the literature values (LIT-LL97, LIT-GKLR)."""
    rec, ok = _sys("u1", {"rings": rings})
    if not ok:
        return rec, False
    agree = {}
    for k, v in rec.items():
        got = v.get("real_form") or v.get("type")
        agree[k] = {"computed": got, "literature": LITERATURE_G.get(k), "agrees": got == LITERATURE_G.get(k),
                    "gaps_ok": v.get("gaps_ok"), "seconds": v.get("seconds")}
    out = {"rings": rec, "check": agree}
    state["u1"] = out
    return out, all(x["agrees"] and x["gaps_ok"] for x in agree.values())


def _u1_run(args: dict[str, Any]) -> dict[str, Any]:
    sys.path.insert(0, str(ROOT / "work" / "engine" / "src"))
    from gaimua.discover import liealg as LA  # noqa: PLC0415

    out = {}
    for k, R in LA.standard_rings(args.get("rings")).items():
        t0 = time.time()
        r = LA.analyse(R)
        r["seconds"] = round(time.time() - t0, 1)
        out[k] = r
    return out


def u4_walls(state: dict[str, Any], height: int = 30, pmax: int = 400) -> tuple[dict[str, Any], bool]:
    """U4: Newton–Hodge decomposition and height one at every wall point; CM-point search per family."""
    rec, ok = _sys("u4", {"height": height, "pmax": pmax})
    if ok:
        state["u4"] = rec
    return rec, ok


def _u4_run(args: dict[str, Any]) -> dict[str, Any]:
    import math  # noqa: PLC0415

    sys.path.insert(0, str(ROOT / "work" / "engine" / "src"))
    import m5_hgmfam as H  # noqa: PLC0415

    from gaimua.discover import ordinary as O  # noqa: PLC0415

    out: dict[str, Any] = {}
    for fam, al in H.FAMILIES.items():
        rows = json.loads((ROOT / "out" / "m5" / "wall" / f"FAM-{fam}.json").read_text("utf-8"))["rows"]
        walls = O.wall_report(rows)
        D = 1
        for a in al:
            D = D * a.denominator // math.gcd(D, a.denominator)
        primes = [p for p in range(5, args["pmax"] + 1) if H.is_prime(p) and (p - 1) % D == 0][:40]
        t0 = time.time()
        cm = O.cm_search(al, primes, height=args["height"], hyper=H.hyper_all, analyse=H.analyse)
        out[fam] = {"walls": walls, "cm": cm, "lifts": O.lift_candidates(walls, cm),
                    "seconds": round(time.time() - t0, 1)}
    return out


# ---------------------------------------------------------------------------------------------- U2 channels on worlds


def _bbf_from_real_form(rf: str) -> tuple[int, int] | None:
    """so(4, b₂ − 2) → the BBF form has signature (3, b₂ − 3)."""
    import re  # noqa: PLC0415

    m = re.fullmatch(r"so\((\d+),(\d+)\)", rf or "")
    if not m or int(m.group(1)) != 4:
        return None
    b2 = int(m.group(2)) + 2
    return 3, b2 - 3


def _profiles(state: dict[str, Any]) -> list[dict[str, Any]]:
    """World profiles; every field is computed by an earlier stage or read from a literature card."""
    from gaimua.discover import toolchannels as TC  # noqa: PLC0415

    u1 = (state.get("u1") or {}).get("rings", {})
    u4 = state.get("u4") or {}
    out = []
    for fam, v in u4.items():
        cands = {c["t0"]: c for c in v["cm"]["candidates"]}
        for w, lift in zip(v["walls"], v["lifts"], strict=True):
            hit = lift["cm_candidates_reducing_here"]
            prof = {"kind": "hypersurface" if fam == "D6" else "other", "field": "finite", "char": "p",
                    "cm_lift": "candidate" if hit else "none",
                    "cm_evidence": ({t: cands[t]["rate"] for t in hit} if hit else
                                    f"rational t0 of height ≤ {v['cm']['height']}: none reduces here"),
                    "block_rank": w["m"], "unit_root": w["unit_root"],
                    "llv": u1.get("sextic4") if fam == "D6" else None}
            out.append({"world": f"{fam} wall ({w['p']},{w['t']})", "leaf": "positivity:rank-3 Tate block",
                        "profile": prof})
    k32 = u1.get("K3[2]")
    if k32:
        out.append({"world": "K3[2]-type fourfold (middle cohomology)", "leaf": "positivity:H4 block",
                    "profile": {"kind": "hyperkahler", "hk_type": "K3[n]", "llv": k32}})
        bbf = _bbf_from_real_form(k32.get("real_form", ""))
        data = TC.cards()["LIT-DK19"]["data"]
        if bbf:
            epw_prim = [bbf[0] - 1, bbf[1]]
            gm = {"kind": "GM-fourfold", "bridge": {
                "card": "LIT-DK19", "twist": data["twist"],
                "source_lattice": {"rank": data["vanishing_rank"], "signature": data["vanishing_signature"],
                                   "from": data["from"]},
                "target_lattice": {"rank": sum(epw_prim), "signature": epw_prim,
                                   "from": f"H²_prim of K3[2] type: BBF {bbf} from g_tot = {k32['real_form']} (U1)"}}}
            out.append({"world": "GM fourfold over C", "leaf": "positivity:HR2 vanishing",
                        "profile": {**gm, "char": "0"}})
            out.append({"world": "GM fourfold over F̄_p", "leaf": "positivity:HR2 vanishing",
                        "profile": {**gm, "char": "p"}})
    q = state.get("quaternion")
    if q:
        out.append({"world": "supersingular E×E (codim 1)", "leaf": "positivity:pure-quaternion block",
                    "profile": {"kind": "abelian", "field": "finite", "compact_action": q}})
    return out


def u2_channels(state: dict[str, Any]) -> tuple[dict[str, Any], bool]:
    from gaimua.discover import toolchannels as TC  # noqa: PLC0415
    from gaimua.discover.knowledge import Leaf  # noqa: PLC0415

    if "quaternion" not in state:
        state["quaternion"] = _quaternion_action()
    res = []
    acted: dict[str, list[str]] = {c: [] for c in TC.IDS}
    certs = {c: 0 for c in TC.IDS}
    for w in _profiles(state):
        lf = Leaf("pos", [1, -1], kind=w["leaf"])
        row: dict[str, Any] = {"world": w["world"], "outcomes": {}}
        for cid in TC.IDS:
            r = TC.RUN[cid](lf, {"profile": w["profile"]})
            kind = "decided" if "decided" in r else "split" if "split" in r else "nothing"
            row["outcomes"][cid] = {"kind": kind, **{k: (v if k != "certificate" else str(v)[:300])
                                                     for k, v in r.items()}}
            if kind in ("decided", "split"):
                acted[cid].append(w["world"])
            elif r.get("certificate") is not None:
                certs[cid] += 1
        res.append(row)
    cover = {c: bool(acted[c]) or certs[c] > 0 for c in TC.IDS}
    out = {"worlds": res, "acted": acted, "certificates": certs, "every_channel_acts_or_certifies": all(cover.values())}
    state["u2"] = out
    return out, all(cover.values())


def _quaternion_action() -> dict[str, Any]:
    """B = (−1, −1)_ℚ (ramified at 2 and ∞; End⁰ of the supersingular elliptic curve in characteristic 2): the
    norm-one group acts on the pure quaternions by conjugation, through SO(3). Irreducibility: the commutant of the
    action has dimension 1. One value of the intersection form on Hom(E, E): q(φ) = −2·nrd(φ)."""
    from fractions import Fraction as Fr  # noqa: PLC0415

    def mul(a: tuple[Fr, ...], b: tuple[Fr, ...]) -> tuple[Fr, ...]:
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3, a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
                a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1, a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0)

    def conj(u: tuple[Fr, ...], x: tuple[Fr, ...]) -> tuple[Fr, ...]:
        n = sum(c * c for c in u)
        y = mul(mul(u, x), (u[0], -u[1], -u[2], -u[3]))
        return tuple(c / n for c in y)
    gens = [(Fr(1), Fr(1), Fr(0), Fr(0)), (Fr(1), Fr(0), Fr(1), Fr(0)), (Fr(1), Fr(0), Fr(0), Fr(1))]
    basis = [(Fr(0), Fr(1), Fr(0), Fr(0)), (Fr(0), Fr(0), Fr(1), Fr(0)), (Fr(0), Fr(0), Fr(0), Fr(1))]
    mats = [[[conj(g, e)[i + 1] for e in basis] for i in range(3)] for g in gens]
    rows = []
    for M in mats:  # (M X − X M)_{ij} = Σ_k M_ik X_kj − X_ik M_kj
        for i in range(3):
            for j in range(3):
                r = [Fr(0)] * 9
                for k in range(3):
                    r[k * 3 + j] += M[i][k]
                    r[i * 3 + k] -= M[k][j]
                rows.append(r)
    rank = 0
    for c in range(9):
        piv = next((r for r in range(rank, len(rows)) if rows[r][c] != 0), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for r in range(len(rows)):
            if r != rank and rows[r][c] != 0:
                f = rows[r][c] / rows[rank][c]
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[rank], strict=True)]
        rank += 1
    commutant = 9 - rank
    return {"group": "norm-one units of B = (−1, −1)_ℚ acting by conjugation", "irreducible": commutant == 1,
            "evidence": f"the commutant of the conjugation action on the pure quaternions has dimension {commutant}",
            "one_value": -2, "value_reason": "q(Γ_φ − deg φ·e₁ − e₂) = −2·nrd(φ) at φ = i, nrd(i) = 1"}


# ---------------------------------------------------------------------------------------------- U5: new lemmas


def u5_prove_new(state: dict[str, Any], module: str, doc: str, imports: list[str], opens: list[str],
                 theorems: list[dict[str, str]], preamble: list[str] | None = None, kernels: int = 4,
                 n_plan: int = 0, n_direct: int = 3, corrections: int = 2, search_seconds: float = 120.0,
                 write: bool = True, direct_tokens: int = 1800) -> tuple[dict[str, Any], bool]:
    """Statements (design:R3) proved by the engine (G-proof v4, then the step search on open subgoals). A theorem may
    use the ones proved before it. When all are proved, the engine writes the module (path checked free), builds it,
    and adds it to the library aggregator."""
    from gaimua.attack.search import Budget, Engine, assemble, search  # noqa: PLC0415
    from gaimua.discover import declindex as DI  # noqa: PLC0415
    from gaimua.discover import genmodel as GM  # noqa: PLC0415
    from gaimua.discover import masked as MK  # noqa: PLC0415
    from gaimua.discover import proofsearch as PSE  # noqa: PLC0415
    from gaimua.discover import proofsynth as PS  # noqa: PLC0415
    from gaimua.discover import synth4 as S4  # noqa: PLC0415
    from gaimua.kernel_client import KernelConfig, KernelPool  # noqa: PLC0415

    target_file = ROOT / "work" / "lean" / (module.replace(".", "/") + ".lean")
    if target_file.exists() and write:
        return {"error": f"{target_file} exists; refusing to overwrite"}, False
    names_t = {th["name"] for th in theorems}  # masked: the engine may not see these lemmas or their proofs
    lib = PS.library()
    ex = S4.Examples.load([x for x in lib if x["name"] not in names_t])
    ex.guard([x["proof"] for x in lib if x["name"] in names_t])
    cfg = KernelConfig(imports=tuple(imports), start_timeout_s=900, call_timeout_s=600,
                       memory_limit_bytes=12 * 2**30)
    pool = KernelPool(size=kernels, config=cfg)
    pool.start()
    results: dict[str, dict[str, Any]] = {}
    timeline: list[dict[str, Any]] = []
    try:
        def call(m: str, p: dict[str, Any]) -> dict[str, Any]:
            return pool.call(m, p).result

        def kcheck(stmt: str, proof: str, ops: list[str]) -> dict[str, Any]:
            o = call("check", {"statement": stmt, "proof": proof, "heartbeats": 4000000, "opens": ops}).get(
                "outcome") or {}
            return {"tag": o.get("tag"), "detail": str(o.get("detail", ""))[:600]}

        def step_many(stmt: str, prefixes: list[list[str]], ops: list[str]) -> list[dict[str, Any]]:
            reps = pool.map("tactic.step", [{"statement": stmt, "tactics": p or ["skip"], "heartbeats": 400000,
                                             "opens": ops} for p in prefixes])
            return [r.result.get("outcome", {"tag": "InternalFailure"}) for r in reps]

        def premises(stmt: str, ops: list[str], k: int) -> list[dict[str, Any]]:
            o = call("index.premises", {"statement": stmt, "opens": ops, "k": min(k, 64)}).get("outcome") or {}
            return list((o.get("value") or {}).get("premises") or [])

        def resolve(names: list[str]) -> dict[str, list[str]]:
            o = call("index.resolve", {"names": names[:64]}).get("outcome") or {}
            return dict((o.get("value") or {}).get("candidates") or {})

        ops = PS.valid_opens(opens, kcheck)
        proved: dict[str, str] = {}
        stmts = {}
        for th in theorems:
            st = PS.to_statement(th["signature"])
            o = step_many(st, [["sorry"]], ops)[0]
            k = (o.get("value") or {}).get("step") if o.get("tag") == "Success" else o.get("tag")
            stmts[th["name"]] = st
            results[th["name"]] = {"statement_elaborates": k == "NoGoals", "proved": False, "tried": []}
            if k != "NoGoals":
                results[th["name"]]["statement_error"] = json.dumps(o, ensure_ascii=False)[:600]

        # closers
        for th in theorems:
            n = th["name"]
            if not results[n]["statement_elaborates"]:
                continue
            intro = " ".join(["intro", *S4.intro_names(th["signature"])]) if S4.intro_names(th["signature"]) else "skip"
            for c in PS.CLOSERS:
                pf = f"by\n  {intro}\n  {c}" if intro != "skip" else f"by {c}"
                if kcheck(stmts[n], pf, ops).get("tag") == "Success":
                    results[n].update({"proved": True, "by": f"closer:{c}", "proof": pf})
                    proved[n] = pf
                    break
        pending: dict[str, list[Any]] = {}
        u5_decls = DI.build(tuple(x for x in imports if x.startswith("GaiMua.Research"))).decls
        todo = [t for t in theorems if results[t["name"]]["statement_elaborates"] and not results[t["name"]]["proved"]]
        if todo:
            t0 = time.time()
            with GM.Generator("G-proof", parallel=2, context=32768) as g:
                for th in todo:  # each statement is self-contained
                    n = th["name"]
                    ctx = S4.Ctx(kcheck=kcheck, step_many=step_many, premises=premises, resolve=resolve,
                                 masked=names_t - set(proved), examples=ex)
                    tgt = {"name": n, "signature": th["signature"]}
                    r = S4.attempt_g(g, ctx, tgt, ops, [], n_plan=n_plan, n_direct=n_direct,
                                     corrections=corrections, direct_tokens=direct_tokens, decls=u5_decls,
                                     n_correct=1, lemmas=[(m, stmts[m], proved[m]) for m in proved])
                    results[n]["tried"].append({"how": "G-proof v4", **{k: v for k, v in r.items()
                                                                       if k not in ("proof", "pending")}})
                    if r["proved"]:
                        results[n].update({"proved": True, "by": r["by"], "proof": r["proof"]})
                        proved[n] = r["proof"]
                    else:
                        pending[n] = r.get("pending", [])
                state.setdefault("generator_calls", []).extend(g.calls)
            timeline.append({"step": "phase G", "seconds": round(time.time() - t0, 1)})
        todo = [t for t in todo if not results[t["name"]]["proved"]]
        if todo:
            t0 = time.time()
            ret = DI.RetrievalProposer(DI.build(tuple(x for x in imports if x != "GaiMua")), set())
            with PSE.session(use_model=True, retrieval=ret, pool=pool) as (_kc, _sf, info):
                for th in todo:
                    n = th["name"]
                    intro = S4.intro_of(th["signature"])

                    def run(stmt: str, start: list[str]) -> list[str] | None:
                        def sm(s: str, prefixes: list[list[str]]) -> list[dict[str, Any]]:
                            return step_many(s, prefixes, ops)
                        eng = Engine(info["propose"], sm, lambda s, p: {"tag": "Success"})
                        att = search(stmt, eng, Budget(expansions=30, kernel_calls=600, seconds=search_seconds,
                                                       width=8), start=tuple(start))
                        if att.outcome != "Success":
                            return None
                        tail = att.proof[len(assemble(list(start))):].strip("\n")
                        return ["\n".join(ln[2:] if ln.startswith("  ") else ln for ln in tail.split("\n"))] \
                            if tail else None
                    ctx = S4.Ctx(kcheck=kcheck, step_many=step_many, masked=set())
                    reps = pending.get(n) or [S4.Repair([], [{"kind": "rest", "prefix": intro}], False)]
                    for rep in reps[:2]:
                        rep2 = S4.close_subgoals(ctx, stmts[n], ops, intro, rep, run)
                        pf = S4.finish(ctx, stmts[n], ops, intro, rep2)
                        if pf:
                            results[n].update({"proved": True, "by": "G-proof v4 + subgoal search", "proof": pf})
                            proved[n] = pf
                            break
                    results[n]["tried"].append({"how": "phase S", "proved": results[n]["proved"]})
            timeline.append({"step": "phase S", "seconds": round(time.time() - t0, 1)})
    finally:
        pool.stop()
    all_ok = all(r["proved"] for r in results.values())
    rec: dict[str, Any] = {"module": module, "results": {k: {kk: vv for kk, vv in v.items()} for k, v in results.items()},
                           "proved": [k for k, v in results.items() if v["proved"]], "timeline": timeline}
    if all_ok and write:
        ns = module
        lines = [f"import {m}" for m in imports if m != "GaiMua"] + ["", "/-!", doc.strip(), "-/", "",
                                                                     f"namespace {ns}", ""]
        lines += [f"open {' '.join(o for o in opens if o in ops)}", ""] if ops else []
        lines += list(preamble or [])
        for th in theorems:
            body = MK._module_form(f"theorem {th['name']} {th['signature']} :=", results[th["name"]]["proof"])  # noqa: SLF001
            lines += [f"/-- {th['doc']} -/", f"theorem {th['name']} {th['signature']} := {body.strip()}", ""]
        lines += [f"end {ns}", ""]
        target_file.parent.mkdir(parents=True, exist_ok=True)
        target_file.write_bytes("\n".join(lines).encode("utf-8"))
        b = MK.build([module])
        rec["build"] = {"ok": b["ok"], "seconds": b["seconds"], "tail": b["tail"][-800:]}
        if b["ok"]:
            agg = ROOT / "work" / "lean" / "GaiMua" / "Research" / "StandardConjectures" / "All.lean"
            txt = agg.read_text("utf-8")
            if f"import {module}\n" not in txt:
                head, sep, rest = txt.partition("\n/-!")
                agg.write_bytes((head.rstrip("\n") + f"\nimport {module}\n" + sep + rest).encode("utf-8"))
            rec["aggregator"] = "added"
    state["u5"] = rec
    return rec, all_ok and rec.get("build", {}).get("ok", not write)


# ---------------------------------------------------------------------------------------------- latent v3


def latent_v3(state: dict[str, Any], max_theorems: int = 60, max_states: int = 6, width: int = 24, eval_width: int = 8,
              fresh: int = 0, kernels: int = 4, seed: int = 3) -> tuple[dict[str, Any], bool]:
    """The latent component on tactic ranking (D81 item 2). Labelled proof states are cached in
    out/m5/rsl/tacrank-data.jsonl; `fresh` > 0 labels that many new theorems in this cycle (taken from the held-out
    files, never seen before) and evaluates on them only."""
    import hashlib  # noqa: PLC0415

    from gaimua.discover import declindex as DI  # noqa: PLC0415
    from gaimua.discover import proofsynth as PS  # noqa: PLC0415
    from gaimua.discover import synth4 as S4  # noqa: PLC0415
    from gaimua.discover import tacrank as TR  # noqa: PLC0415
    from gaimua.kernel_client import KernelConfig, KernelPool  # noqa: PLC0415
    from gaimua.proposers.protocol import ProposalRequest  # noqa: PLC0415

    data_file = ROOT / "out" / "m5" / "rsl" / "tacrank-data.jsonl"
    have = [json.loads(x) for x in data_file.read_text("utf-8").splitlines()] if data_file.exists() else []
    seen = {r["theorem"] for r in have}
    lib = [x for x in PS.library() if x["proof"].lstrip().startswith("by") and x["file"] != "RSLTheory"]

    def held_file(f: str) -> bool:
        return int(hashlib.sha256(f.encode()).hexdigest(), 16) % 4 == 0

    def eligible(x: dict[str, Any]) -> bool:
        n = len(S4.steps_of(x["proof"]))
        return 2 <= n <= 14 and x["name"] not in seen
    if len(seen) < max_theorems and not fresh:
        todo = [x for x in lib if eligible(x)]
        rng = random.Random(seed)
        rng.shuffle(todo)
        todo = todo[:max_theorems - len(seen)]
    elif fresh:
        todo = [x for x in lib if eligible(x) and held_file(x["file"])][:fresh]
    else:
        todo = []
    t0 = time.time()
    new: list[dict[str, Any]] = []
    if todo:
        cfg = KernelConfig(imports=("GaiMua", "GaiMua.Research.StandardConjectures.All"), start_timeout_s=900,
                           call_timeout_s=600, memory_limit_bytes=12 * 2**30)
        pool = KernelPool(size=kernels, config=cfg)
        pool.start()
        try:
            def call(m: str, p: dict[str, Any]) -> dict[str, Any]:
                return pool.call(m, p).result

            def kcheck(stmt: str, proof: str, ops: list[str]) -> dict[str, Any]:
                o = call("check", {"statement": stmt, "proof": proof, "heartbeats": 400000, "opens": ops}).get(
                    "outcome") or {}
                return {"tag": o.get("tag")}

            def step_many(stmt: str, prefixes: list[list[str]], ops: list[str]) -> list[dict[str, Any]]:
                reps = pool.map("tactic.step", [{"statement": stmt, "tactics": p, "heartbeats": 400000, "opens": ops}
                                                for p in prefixes])
                return [r.result.get("outcome", {"tag": "InternalFailure"}) for r in reps]
            idx = DI.build(("GaiMua.Research.StandardConjectures.All",))

            def propose(th: dict[str, Any], goals: list[str], prefix: list[str]) -> list[str]:
                rp = DI.RetrievalProposer(idx, {th["name"].split(".")[-1]})
                rec = rp.propose(ProposalRequest("tacrank", th["statement"], tuple(goals), tuple(prefix), n=width))
                return [c.tactic for c in rec.candidates]

            ths = []
            for x in todo:
                st = PS.to_statement(x["signature"])
                ths.append({"name": x["name"], "statement": st, "proof": x["proof"], "file": x["file"],
                            "opens": PS.valid_opens(x["opens"], kcheck), "signature": x["signature"]})

            def intro_of(th: dict[str, Any]) -> list[str]:
                names = PS.binder_names(th["signature"])
                return ["intro " + " ".join(names)] if names else []
            new = TR.label(ths, step_many, propose, S4.steps_of, intro_of, max_states=max_states, width=width)
        finally:
            pool.stop()
        data_file.parent.mkdir(parents=True, exist_ok=True)
        with data_file.open("ab") as fh:
            for r in new:
                fh.write((json.dumps(r, ensure_ascii=False) + "\n").encode("utf-8"))
    label_s = round(time.time() - t0, 1)
    data = have + new
    usable = [r for r in data if any(r["progress"])]
    if fresh and new:
        held = [r for r in new if any(r["progress"])]
        train = [r for r in usable if r["theorem"] not in {x["theorem"] for x in held}]
    else:
        held = [r for r in usable if held_file(r["file"])]
        train = [r for r in usable if not held_file(r["file"])]
    ev = TR.evaluate(train, held, width=eval_width, seed=seed)
    rec = {"labelled_states": len(data), "new_states": len(new), "label_seconds": label_s,
           "theorems": len({r["theorem"] for r in data}), "evaluation": ev, "kept": ev["latent_beats_explicit"],
           "held_out": "fresh theorems of this cycle" if (fresh and new) else "files with sha256 ≡ 0 mod 4"}
    state["latent"] = rec
    return rec, True


# ---------------------------------------------------------------------------------------------- T3 leaf map


def t3_map(state: dict[str, Any]) -> tuple[dict[str, Any], bool]:
    """The leaf map of the two walls after this cycle (v19.1 §2): what the new channels did on each leaf."""
    u2 = state.get("u2") or {}
    u4 = state.get("u4") or {}
    u1 = (state.get("u1") or {}).get("rings", {})
    arith = []
    for fam, v in u4.items():
        cm = [c["t0"] for c in v["cm"]["candidates"]]
        lifted = sum(1 for x in v["lifts"] if x["cm_candidates_reducing_here"])
        nh = sorted({tuple(p["rank"] for p in w["pieces"]) for w in v["walls"]})
        arith.append({"family": fam, "walls": len(v["walls"]), "unit_root": sum(w["unit_root"] for w in v["walls"]),
                      "newton_hodge_pieces": [list(x) for x in nh], "cm_candidates": cm,
                      "walls_with_cm_candidate": lifted})
    decided = {c: ws for c, ws in (u2.get("acted") or {}).items() if ws}
    geo = {"K3[2] type": (u1.get("K3[2]") or {}).get("real_form"), "Kum2 (Verbitsky component)":
           (u1.get("Kum2") or {}).get("real_form"), "cubic fourfold": (u1.get("cubic4") or {}).get("type"),
           "Dwork sextic fourfold": (u1.get("sextic4") or {}).get("type")}
    walls_open = all(not any(o["kind"] == "decided" for o in w["outcomes"].values())
                     for w in u2.get("worlds", []) if " wall " in w["world"])
    rec = {"arithmetic_wall": arith, "geometric_wall_symmetry": geo, "channels_that_acted": decided,
           "wall_points_decided_by_new_channels": not walls_open,
           "reading": ("no wall point of the Dwork families is decided by the new channels; the leaf map records the "
                       "Newton–Hodge pieces, the CM-lift candidates and the applicability certificates")
           if walls_open else "some wall points are decided by the new channels (see u2)"}
    state["t3_map"] = rec
    return rec, True


# ---------------------------------------------------------------------------------------------- acceptance v19


def accept_v19(state: dict[str, Any], cycle: str, r3_units: list[dict[str, str]]) -> tuple[dict[str, Any], bool]:
    """Standards v3/v4 and the R3 share. Every entry says whether it was measured in this cycle (`fresh`) or carried
    from an earlier record (`carried`, with the record); the regression gate of the same cycle re-checks the carried
    artefacts."""
    from gaimua.discover import provenance as PV  # noqa: PLC0415

    def rec(r: str, k: str) -> dict[str, Any]:
        return json.loads((ROOT / "out" / "m5" / "attack" / r / f"{k}.json").read_text("utf-8"))
    v4 = rec("P105", "V4")["counts"]
    std: dict[str, Any] = {k: {"verdict": v, "source": "carried (P99/P105)"} for k, v in v4["standards"].items()}
    s4 = state.get("s4", {})
    if s4:
        tot = sum(len(v["targets"]) for v in s4.values())
        pr = sum(len(v["proved"]) for v in s4.values())
        std["S4′"] = {"verdict": "pass" if pr == tot else f"fail ({pr}/{tot})", "source": "fresh (cache off)"
                      if not any(v.get("cache_used") for v in s4.values()) else "fresh (cache on)"}
    n2 = rec("P107", "N2")["counts"]["recovery_all"]
    std["S9"] = {"verdict": "pass" if (n2["rate"] or 0) >= 0.7 and (n2["same_rate"] or 0) > (n2["cross_rate"] or 0)
                 else f"fail ({n2['rate']})", "source": "carried (P107 N2)"}
    if "m3_inferred" in state:
        fams = state["m3_inferred"]["families"]
        ok = all(v["program"] and v["held_out"][0] == v["held_out"][1] for v in fams.values())
        std["M3 creation (synthesized channel on held-out families)"] = {
            "verdict": "pass" if ok else "fail", "source": "fresh (execution-inferred synthesis, held-out primes)"}
    pred = {k: {"verdict": v, "source": "carried (P105)"} for k, v in v4["predictions"].items()}
    if "latent" in state:
        pred["latent beats explicit"] = {"verdict": bool(state["latent"]["kept"]),
                                         "source": "fresh (tactic ranking, D81 item 2)"}
    if "gcode" in state:
        pred["meta repairs replace R3 repairs"] = {"verdict": state["gcode"]["admitted"] == state["gcode"]["of"],
                                                   "source": "fresh (G-code replays)"}
    units: list[dict[str, str]] = []
    for f, v in s4.items():
        units += [{"step": f"regenerated {t} ({f})", "source": "engine"} for t in v["proved"]]
    if "gcode" in state:
        units += [{"step": f"G-code repair {k}", "source": "engine"} for k in ("a_opens", "b_binders", "c_latency")
                  if state["gcode"][k]["admitted"]]
    if "m3_inferred" in state:
        units += [{"step": f"M3 inferred program grounded on {f}", "source": "engine"}
                  for f, v in state["m3_inferred"]["families"].items() if v["program"]]
    if state.get("latent", {}).get("kept"):
        units.append({"step": "latent tactic ranker kept", "source": "engine"})
    if "t3_k1" in state:
        units += [{"step": f"spinor-class law on {f}", "source": "engine"} for f, v in state["t3_k1"]["families"].items()
                  if any("const-up-to-p" in k for k in v)]
    if state.get("u1"):
        units.append({"step": "total Lie algebras from ring data (U1 mechanism)", "source": "engine"})
    if state.get("u4"):
        units.append({"step": "Newton–Hodge decomposition at the walls (U4)", "source": "engine"})
        if any(v["cm"]["candidates"] for v in state["u4"].values()):
            units.append({"step": "CM-point candidates by wall rates (U4)", "source": "engine"})
    if state.get("u2"):
        if any(state["u2"]["acted"].values()):
            units.append({"step": "a new channel decided a leaf (U2)", "source": "engine"})
        units.append({"step": "applicability certificates of the new channels (U2)", "source": "engine"})
    if state.get("u5"):
        units += [{"step": f"proved {n} (U5)", "source": "engine"} for n in state["u5"].get("proved", [])]
    if state.get("meta_spec"):
        units.append({"step": "next cycle spec generated by the meta layer", "source": "engine:meta"})
    units += r3_units
    log = ROOT / "work" / "m5" / "cycles" / "r3-log.jsonl"  # session-model edits made while the cycle ran
    if log.exists():
        for ln in log.read_text("utf-8").splitlines():
            x = json.loads(ln)
            if x["cycle"] == cycle:
                units.append({"step": x["step"], "source": x["source"]})
    led = PV.record_v2(cycle, [{"step": u["step"], "source": "engine" if u["source"] == "engine:meta" else u["source"]}
                               for u in units])
    share = led["cycles_v2"][cycle]["r3_share"]
    v3 = all(str(x["verdict"]).startswith("pass") for k, x in std.items() if k.startswith("S"))
    v4_ok = v3 and all(str(x["verdict"]).startswith("pass") for k, x in std.items() if k.startswith("M")) and \
        all(x["verdict"] is True for x in pred.values())
    r = {"standards": std, "predictions": pred, "units": len(units),
         "r3_units": sum(1 for u in units if u["source"] in PV.R3_KINDS),
         "unit_list": units, "r3_share_v2": share, "v3_met": v3, "v4_met": v4_ok, "r3_target_met": share <= 0.2}
    state["accept"] = r
    return r, True


# ---------------------------------------------------------------------------------------------- meta: next spec


def _next_name(cycle: str) -> str:
    import re  # noqa: PLC0415

    m = re.fullmatch(r"(.*?)(\d+)", cycle)
    return f"{m.group(1)}{int(m.group(2)) + 1}" if m else cycle + "-next"


def meta_spec(state: dict[str, Any], base: str, next_cycle: str, budget_seconds: float = 1800.0
              ) -> tuple[dict[str, Any], bool]:
    """The meta layer writes the next cycle's spec from this cycle's records (budgets, stage switches); the session
    model only reviews it. Rules (engine-general): a stage that succeeded and whose input digest is unchanged is
    switched to reuse; the proof budgets follow the measured yield per sample mode; the total is held under
    `budget_seconds`."""
    spec = json.loads((ROOT / "work" / "m5" / "cycles" / f"{base}.json").read_text("utf-8"))
    out = ROOT / "work" / "m5" / "cycles" / f"{next_cycle}.json"
    if out.exists():
        return {"error": f"{out.name} exists"}, False
    cyc = ROOT / "out" / "m5" / "cycles" / spec["cycle"]
    times = {}
    for s in spec["stages"]:
        f = cyc / f"{s['id']}.json"
        if f.exists():
            times[s["id"]] = json.loads(f.read_text("utf-8")).get("seconds", 0.0)
    changes = []
    s4 = state.get("s4", {})
    for s in spec["stages"]:
        if s["fn"] == "s4_v4" and s4:
            res = next(iter(s4.values()))["results"]
            modes: dict[str, list[int]] = {}
            for v in res.values():
                for tr in v.get("tried", []):
                    for x in tr.get("tried", []) or []:
                        m = str(x.get("sample", "")).split(" ")[0]
                        if m:
                            modes.setdefault(m, [0, 0])
                            modes[m][0] += 1
                            modes[m][1] += x.get("outcome") == "Success"
            a = s["args"]
            for mode, key in (("plan", "n_plan"), ("direct", "n_direct")):
                n, ok = modes.get(mode, [0, 0])
                if n >= 4 and ok == 0 and a.get(key, 0) > 1:
                    a[key] = a[key] - 1
                    changes.append(f"{s['id']}: {key} {a[key] + 1} → {a[key]} (0 successes in {n} samples)")
            if all(v["proved"] and v.get("round", 0) == 0 for v in res.values()) and a.get("rounds", 2) > 1:
                a["rounds"] = 1
                changes.append(f"{s['id']}: rounds → 1 (all proved in round 0)")
    keep = []
    for s in spec["stages"]:
        a = s.get("args", {})
        if s["fn"] == "u5_prove_new" and (ROOT / "work" / "lean" / (a["module"].replace(".", "/") + ".lean")).exists():
            if a.get("write", True):
                a["write"] = False
                changes.append(f"{s['id']}: prove-only (the module exists); names and proofs masked from the engine")
        if s["fn"] in ("accept_v19", "accept"):
            a["cycle"] = next_cycle
            a["r3_units"] = [{"step": "review of the generated spec", "source": "design:R3"}]
            changes.append(f"{s['id']}: cycle → {next_cycle}; R3 units → the review of this spec")
        if s["fn"] == "meta_spec":
            a["base"] = next_cycle
            a["next_cycle"] = _next_name(next_cycle)
        if s["fn"] == "latent_v3":
            a["seed"] = int(a.get("seed", 3)) + 1
            changes.append(f"{s['id']}: seed → {a['seed']} (the ranker is retrained, not reused)")
        keep.append(s)
    spec["stages"] = keep
    total = sum(times.values())
    if total > budget_seconds:
        for s in spec["stages"]:
            if s["fn"] == "s4_v4":
                a = s["args"]
                if a.get("corrections", 2) > 1:
                    a["corrections"] = a.get("corrections", 2) - 1
                    changes.append(f"{s['id']}: corrections → {a['corrections']} (cycle {total:.0f} s > budget)")
    spec["cycle"] = next_cycle
    spec["plan"] = (spec.get("plan", "") + f" | generated by the meta layer from {base} "
                    f"({len(changes)} changes); provenance engine:meta")
    spec["generated_by"] = {"source": "engine:meta", "from": base, "changes": changes}
    out.write_bytes((json.dumps(spec, ensure_ascii=False, indent=1) + "\n").encode("utf-8"))
    rec = {"written": out.name, "changes": changes, "measured_seconds": times, "total_seconds": round(total, 1)}
    state["meta_spec"] = rec
    return rec, True


STAGES = {**V18.STAGES, "s4_v4": s4_v4, "u1_liealg": u1_liealg, "u4_walls": u4_walls, "u2_channels": u2_channels,
          "u5_prove_new": u5_prove_new, "latent_v3": latent_v3, "t3_map": t3_map, "accept_v19": accept_v19,
          "meta_spec": meta_spec}

__all__ = ["STAGES"]

if __name__ == "__main__":
    for _k, _f in (("--u1", _u1_run), ("--u4", _u4_run)):
        if _k in sys.argv:
            print(json.dumps(_f(json.loads(sys.argv[sys.argv.index(_k) + 1])), ensure_ascii=False, default=str))
