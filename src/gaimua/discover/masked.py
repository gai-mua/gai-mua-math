"""Masked environments compiled as Lean modules (plan v18 X0): engine-general.

A masked regeneration of a theorem T of a module M may use what precedes T in M, except the masked theorems that the
engine has not regenerated. v16.2–v17 inlined those predecessors as `have` steps into every proof state; M1 measured
that this slows every tactic step up to ×28. Here the predecessors are compiled once into a module of their own:

* `prefix_module(path, target, masked, regenerated, tag)` writes `GaiMua/Masked/<Stem>_<tag>.lean`: the imports of M,
  then the declarations of M that come before T in file order, without the masked ones (a regenerated one keeps its
  engine proof), and without any declaration whose proof names a removed one (transitively). The namespace is moved
  under `GaiMuaMasked.<tag>` so that several masked modules can be imported into one kernel at once.
* `build(modules)` builds them with lake (one call) and returns the time; a module that fails to build is reported.
* The kernel then imports the environment plus the masked modules, and a target is searched with `opens` of its own
  masked namespace: predecessors are constants, and no step re-elaborates them.

The masked modules are build artifacts: they are not imported by the research library, its audit or its freeze.
"""

from __future__ import annotations

import re
import subprocess
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[4]
LEAN = ROOT / "work" / "lean"
OUTDIR = LEAN / "GaiMua" / "Masked"
DECL = re.compile(
    r"^(?:open [^\n]+ in\n)?(?:/--(?:(?!-/).)*-/\n)?(?:open [^\n]+ in\n)?(?:@\[[^\]]*\]\n)?"
    r"(?:noncomputable )?(?:theorem|lemma|def) (\S+)",
    re.S | re.M,
)


def _blocks(text: str) -> tuple[str, list[tuple[str, str]], str]:
    """(head, [(name, block)], tail): head is everything before the first declaration (imports, doc, namespace,
    opens), tail is the trailing `end` line(s)."""
    starts = [(m.start(), m.group(1)) for m in DECL.finditer(text)]
    if not starts:
        return text, [], ""
    head = text[: starts[0][0]]
    end_m = list(re.finditer(r"^end\s+\S+\s*$", text, re.M))
    tail_start = end_m[-1].start() if end_m else len(text)
    blocks = []
    for i, (st, name) in enumerate(starts):
        en = starts[i + 1][0] if i + 1 < len(starts) else tail_start
        blocks.append((name, text[st:en]))
    return head, blocks, text[tail_start:]


def _module_form(block: str, proof: str) -> str:
    """A regenerated proof was checked against `∀ binders, T` and starts by introducing the binders; inside the
    module the binders are already in scope, so that first `intro` line is dropped."""
    from gaimua.discover import proofsynth as PS  # noqa: PLC0415

    m = re.search(r"theorem\s+\S+(.*?):=", block, re.S)
    names = PS.binder_names(" ".join(m.group(1).split())) if m else []
    lines = proof.strip().split("\n")
    if names and len(lines) > 1 and lines[0].strip() == "by" and lines[1].strip() == "intro " + " ".join(names):
        rest = lines[2:]
        return "by\n" + "\n".join(rest) if rest else "by\n  skip"
    return proof


def _replace_proof(block: str, proof: str) -> str:
    """Replace the proof of a theorem block (after its top-level `:=`) by `proof` (in module form)."""
    proof = _module_form(block, proof)
    depth = 0
    i = block.index("theorem") if "theorem" in block else 0
    while i < len(block) - 1:
        ch = block[i]
        if ch in "([{⦃⟨":
            depth += 1
        elif ch in ")]}⦄⟩":
            depth -= 1
        elif depth == 0 and block.startswith(":=", i):
            return block[:i] + ":= " + proof.strip() + "\n\n"
        i += 1
    return block


def prefix_module(path: Path, target: str, masked: set[str], regenerated: dict[str, str], tag: str) -> dict[str, Any]:
    text = path.read_text("utf-8")
    head, blocks, tail = _blocks(text)
    names = [n for n, _ in blocks]
    if target not in names:
        raise ValueError(f"{target} not in {path.name}")
    pre = blocks[: names.index(target)]
    removed = {n for n, _ in pre if n in masked and n not in regenerated}
    kept: list[tuple[str, str]] = []
    changed = True
    while changed:
        changed = False
        kept = []
        for n, b in pre:
            if n in removed:
                continue
            body = b if n not in regenerated else _replace_proof(b, regenerated[n])
            if any(re.search(rf"(?<![\w.']){re.escape(r)}(?![\w'])", body.split(":=", 1)[-1]) for r in removed):
                removed.add(n)
                changed = True
                break
            kept.append((n, body))
    ns_m = re.search(r"^namespace\s+(\S+)", head, re.M)
    ns = ns_m.group(1) if ns_m else ""
    new_ns = f"GaiMuaMasked.{tag}.{ns}" if ns else f"GaiMuaMasked.{tag}"
    known = _namespaces()
    parts = ns.split(".") if ns else []
    parents = [".".join(parts[:k]) for k in range(len(parts), 0, -1)]

    def absolute(x: str) -> str:
        for par in parents:
            if f"{par}.{x}" in known:
                return f"{par}.{x}"
        return x

    def fix_open(m: re.Match[str]) -> str:
        return m.group(1) + " ".join(absolute(x) if x != "in" else x for x in m.group(2).split())

    head = re.sub(r"^(open\s+)([^\n]+)", fix_open, head, flags=re.M)
    kept = [(n, re.sub(r"^(open\s+)([^\n]+)", fix_open, b, flags=re.M)) for n, b in kept]
    opens_par = ("\nopen " + " ".join(parents) + "\n") if parents else ""
    head2 = (
        head.replace(f"namespace {ns}", f"namespace {new_ns}{opens_par}") if ns else head + f"\nnamespace {new_ns}\n"
    )
    head2 = re.sub(r"^module\s*\n", "", head2, flags=re.M)
    tail2 = f"\nend {new_ns}\n"
    OUTDIR.mkdir(parents=True, exist_ok=True)
    mod = f"{path.stem}_{tag}"
    f = OUTDIR / f"{mod}.lean"
    f.write_bytes((head2 + "".join(b for _, b in kept) + tail2).encode("utf-8"))  # LF on every platform
    return {
        "module": f"GaiMua.Masked.{mod}",
        "file": str(f),
        "namespace": new_ns,
        "kept": [n for n, _ in kept],
        "removed": sorted(removed),
    }


_NS: set[str] = set()


def _namespaces() -> set[str]:
    if not _NS:
        for f in (LEAN / "GaiMua").rglob("*.lean"):
            if "Masked" in f.parts:
                continue
            _NS.update(re.findall(r"^namespace\s+(\S+)", f.read_text("utf-8"), re.M))
    return _NS


def _lake() -> str:
    for c in (Path.home() / ".elan" / "bin" / "lake.exe", Path.home() / ".elan" / "bin" / "lake"):
        if c.exists():
            return str(c)
    return "lake"


def build(modules: list[str], timeout: int = 1800) -> dict[str, Any]:
    t0 = time.time()
    r = subprocess.run(  # noqa: PLW1510, S603
        [_lake(), "build", *modules], cwd=str(LEAN), capture_output=True, text=True, encoding="utf-8", timeout=timeout
    )
    ok = r.returncode == 0
    return {"ok": ok, "seconds": round(time.time() - t0, 1), "tail": (r.stdout + r.stderr)[-1500:] if not ok else ""}


__all__ = ["build", "prefix_module"]
