"""One kernel process: start, call, bound, verify, stop.

Isolation is by process: the kernel runs in its own process with only standard input and output as its channel, a
scrubbed environment and the Lean directory as its working directory, so a crash or an exhausted budget ends that
process and nothing else. Operating-system sandboxing beyond this (network denial, filesystem confinement) is not
provided by the client in 1.0.0 and is recorded as a limitation of the trusted-base dossier (Chapter 67).
"""

from __future__ import annotations

import json
import os
import queue
import subprocess
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Final, cast

import psutil

from gaimua.canon import CanonError, frame, jcs
from gaimua.outcome import InternalFailure, Outcome, Timeout, from_wire
from gaimua.trace import implements

RPC_DOMAIN: Final = "GAI-MUA/JCS/KERNEL-RPC/v1"
RPC_SCHEMA: Final = "gaimua.kernel.request/v1"
GIB: Final = 1024**3


def _default_lean_dir() -> Path:
    override = os.environ.get("GAIMUA_LEAN_DIR")
    return Path(override) if override else Path(__file__).resolve().parents[3] / "lean"


def _default_toolchain() -> Path:
    return Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0-rc2"


@dataclass(frozen=True, slots=True)
class KernelConfig:
    """Where the kernel is and how each call is bounded."""

    lean_dir: Path = field(default_factory=_default_lean_dir)
    toolchain: Path = field(default_factory=_default_toolchain)
    imports: tuple[str, ...] = ("GaiMua",)
    call_timeout_s: float = 120.0
    start_timeout_s: float = 300.0
    memory_limit_bytes: int = 6 * GIB
    authority_keys: Path | None = None

    @property
    def executable(self) -> Path:
        """The built `gaimua-kernel` executable."""
        name = "gaimua-kernel.exe" if os.name == "nt" else "gaimua-kernel"
        return self.lean_dir / ".lake" / "build" / "bin" / name

    def lean_path(self) -> str:
        """The library search path: the project's build and every package's build."""
        dirs = [self.lean_dir / ".lake" / "build" / "lib" / "lean"]
        manifest = self.lean_dir / "lake-manifest.json"
        pkgs_dir = self.lean_dir / ".lake" / "packages"
        roots: list[Path] = []
        if manifest.is_file():
            doc = json.loads(manifest.read_text(encoding="utf-8"))
            for pkg in doc.get("packages", []):
                if pkg.get("type") == "path":
                    roots.append(Path(pkg["dir"]))
                else:
                    roots.append(pkgs_dir / pkg["name"])
        elif pkgs_dir.is_dir():
            roots = [p for p in pkgs_dir.iterdir() if p.is_dir()]
        dirs += sorted(r / ".lake" / "build" / "lib" / "lean" for r in roots)
        return os.pathsep.join(str(d) for d in dirs)

    def environment(self) -> dict[str, str]:
        """A scrubbed environment: the pinned toolchain, the search path, and what the system needs to start a process.

        The toolchain's `bin` comes first on `PATH`: the executable links its shared runtime from there.
        """
        keep = ("SYSTEMROOT", "WINDIR", "TEMP", "TMP", "HOME", "USERPROFILE")
        env = {k: os.environ[k] for k in keep if k in os.environ}
        env["PATH"] = os.pathsep.join([str(self.toolchain / "bin"), os.environ.get("PATH", "")])
        env["LEAN_SYSROOT"] = str(self.toolchain)
        env["LEAN_PATH"] = self.lean_path()
        return env


@dataclass(frozen=True, slots=True)
class KernelReply:
    """A verified reply of the kernel: the outcome and the fields every kernel result carries."""

    outcome: Outcome
    request_digest: str
    consistency_hash: str
    result: dict[str, Any]


class KernelUnavailableError(RuntimeError):
    """The kernel process could not be started, or did not answer `info`."""


def request_digest(request: dict[str, Any]) -> str:
    """The digest of a request under the kernel-RPC domain, computed in Python independently of Lean."""
    payload = jcs.canonical_bytes(request)
    return frame.digest(RPC_DOMAIN, RPC_SCHEMA, b"", frame.JCS, payload).hex


class KernelProcess:
    """A warm kernel process serving one request at a time."""

    def __init__(self, config: KernelConfig | None = None) -> None:
        self.config = config or KernelConfig()
        self._proc: subprocess.Popen[bytes] | None = None
        self._lines: queue.Queue[bytes | None] = queue.Queue()
        self._next_id = 1
        self._lock = threading.Lock()
        self.info: dict[str, Any] = {}
        self.consistency_hash = ""
        self.restarts = 0

    # ---------------------------------------------------------------------------------------------- lifecycle
    def start(self) -> None:
        """Start the process and pin its consistency hash from `info`."""
        exe = self.config.executable
        if not exe.is_file():
            raise FileNotFoundError(f"{exe} is not built; run `lake build gaimua-kernel` in {self.config.lean_dir}")
        args = [str(exe)]
        for m in self.config.imports:
            args += ["--import", m]
        if self.config.authority_keys is not None:
            args += ["--authority-keys", str(self.config.authority_keys)]
        self._lines = queue.Queue()
        self._proc = subprocess.Popen(  # noqa: S603
            args,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            cwd=self.config.lean_dir,
            env=self.config.environment(),
        )
        threading.Thread(target=self._read, args=(self._proc,), daemon=True).start()
        reply = self._exchange("info", None, self.config.start_timeout_s, pinned=None)
        if isinstance(reply, InternalFailure | Timeout):
            self.stop()
            raise KernelUnavailableError(f"gaimua-kernel did not start: {reply}")
        self.info = cast(dict[str, Any], reply.result["info"])
        self.consistency_hash = reply.consistency_hash

    def stop(self) -> None:
        """Close standard input and end the process."""
        p, self._proc = self._proc, None
        if p is None:
            return
        try:
            if p.stdin:
                p.stdin.close()
            p.wait(timeout=5)
        except (OSError, subprocess.TimeoutExpired):
            p.kill()
            p.wait()

    def _kill(self) -> None:
        p, self._proc = self._proc, None
        if p is not None:
            p.kill()
            p.wait()
        self.restarts += 1

    def _read(self, p: subprocess.Popen[bytes]) -> None:
        assert p.stdout is not None
        for line in p.stdout:
            self._lines.put(line)
        self._lines.put(None)

    def __enter__(self) -> KernelProcess:
        self.start()
        return self

    def __exit__(self, *_: object) -> None:
        self.stop()

    # -------------------------------------------------------------------------------------------------- calls
    @implements("GM-TRE-049", "GM-FML-024")
    def call(self, method: str, params: dict[str, Any] | None = None, timeout_s: float | None = None) -> KernelReply:
        """One request; the reply is verified, and a transport failure becomes `Timeout` or `InternalFailure`."""
        with self._lock:
            if self._proc is None or self._proc.poll() is not None:
                self.start()
            pinned = self.consistency_hash
            r = self._exchange(method, params, timeout_s or self.config.call_timeout_s, pinned=pinned)
            if isinstance(r, KernelReply):
                return r
            return KernelReply(r, "", pinned, {})

    @implements("GM-TRE-049")
    def judge(self, judgment: str, **params: Any) -> Outcome:
        """Run one judgment of `GaiMua.Core` through `judge`; the outcome is the kernel's."""
        return self.call("judge", {"judgment": judgment, **params}).outcome

    def _exchange(
        self, method: str, params: dict[str, Any] | None, timeout_s: float, pinned: str | None
    ) -> KernelReply | Timeout | InternalFailure:
        p = self._proc
        assert p is not None
        assert p.stdin is not None
        rid = self._next_id
        self._next_id += 1
        req: dict[str, Any] = {"jsonrpc": "2.0", "id": rid, "method": method}
        if params is not None:
            req["params"] = params
        try:
            line = jcs.canonical(req)
        except CanonError as e:
            return InternalFailure(f"request is not canonical JSON: {e}")
        digest = request_digest(req)
        try:
            p.stdin.write(line.encode("utf-8") + b"\n")
            p.stdin.flush()
        except OSError as e:
            self._kill()
            return InternalFailure(f"kernel process is not accepting requests: {e}")
        raw = self._await(p, timeout_s)
        if isinstance(raw, Timeout | InternalFailure):
            return raw
        return self._verify(raw, rid, digest, pinned)

    def _await(self, p: subprocess.Popen[bytes], timeout_s: float) -> bytes | Timeout | InternalFailure:
        deadline = time.monotonic() + timeout_s
        try:
            proc = psutil.Process(p.pid)
        except psutil.Error:
            proc = None
        while True:
            try:
                raw = self._lines.get(timeout=0.1)
            except queue.Empty:
                raw = b""
            if raw is None:
                self._kill()
                return InternalFailure("the kernel process ended without a reply")
            if raw:
                return raw
            if time.monotonic() > deadline:
                self._kill()
                return Timeout(f"wall clock {timeout_s:g} s")
            if proc is not None:
                try:
                    rss = proc.memory_info().rss
                except psutil.Error:
                    rss = 0
                if rss > self.config.memory_limit_bytes:
                    self._kill()
                    return Timeout(f"resident memory {self.config.memory_limit_bytes / GIB:g} GiB")

    def _verify(self, raw: bytes, rid: int, digest: str, pinned: str | None) -> KernelReply | InternalFailure:
        text = raw.decode("utf-8", errors="replace").rstrip("\r\n")
        try:
            msg = jcs.parse(text)
        except CanonError as e:
            return InternalFailure(f"the reply is not JSON: {e}")
        if not isinstance(msg, dict) or jcs.canonical(msg) != text:
            return InternalFailure("the reply is not RFC 8785 canonical JSON")
        if msg.get("id") != rid:
            return InternalFailure(f"the reply answers request {msg.get('id')!r}, not {rid}")
        if "error" in msg:
            err = cast(dict[str, Any], msg["error"])
            return InternalFailure(f"JSON-RPC error {err.get('code')}: {err.get('message')}")
        result = msg.get("result")
        if not isinstance(result, dict):
            return InternalFailure("the reply has no result object")
        if result.get("request_digest") != digest:
            return InternalFailure("the request digest of the reply differs from the digest computed in Python")
        h = result.get("kernel_consistency_hash")
        if not isinstance(h, str) or (pinned is not None and h != pinned):
            return InternalFailure("the kernel consistency hash changed or is missing")
        if "info" in result:
            out: Outcome = from_wire({"tag": "Success", "value": result["info"]})
        else:
            for k in ("outcome", "judgments", "world", "licence", "holds_on"):
                if k not in result:
                    return InternalFailure(f"the kernel result lacks '{k}' (F-GMU-KERNEL-RESULT-UNBOUND)")
            try:
                out = from_wire(cast(dict[str, Any], result["outcome"]))
            except (KeyError, ValueError) as e:
                return InternalFailure(f"the outcome is malformed: {e}")
        return KernelReply(out, digest, h, cast(dict[str, Any], result))
