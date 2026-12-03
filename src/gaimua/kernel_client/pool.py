"""A pool of warm kernel processes (BUILD-SOFTWARE §2.3: about 4-6 GB each, six by default on the reference host).

Each process serves one request at a time; a call takes a free process, and a process that timed out or crashed
is restarted on its next use. Every process must report the same kernel consistency hash: a pool whose processes
disagree refuses to start, because their answers would not be answers of one kernel.
"""

from __future__ import annotations

import queue
from collections.abc import Iterable
from concurrent.futures import ThreadPoolExecutor
from typing import Any

from gaimua.kernel_client.process import KernelConfig, KernelProcess, KernelReply
from gaimua.outcome import Outcome


class KernelPool:
    """`size` kernel processes behind one call interface."""

    def __init__(self, size: int = 6, config: KernelConfig | None = None) -> None:
        if size < 1:
            raise ValueError("a pool has at least one process")
        self.config = config or KernelConfig()
        self.size = size
        self._free: queue.Queue[KernelProcess] = queue.Queue()
        self._all: list[KernelProcess] = []
        self.consistency_hash = ""

    def start(self) -> None:
        """Start every process in parallel and check that they agree on the consistency hash."""
        procs = [KernelProcess(self.config) for _ in range(self.size)]
        with ThreadPoolExecutor(max_workers=self.size) as ex:
            list(ex.map(KernelProcess.start, procs))
        hashes = {p.consistency_hash for p in procs}
        if len(hashes) != 1:
            for p in procs:
                p.stop()
            raise RuntimeError(f"kernel processes disagree on the consistency hash: {sorted(hashes)}")
        self.consistency_hash = hashes.pop()
        self._all = procs
        for p in procs:
            self._free.put(p)

    def stop(self) -> None:
        """Stop every process."""
        for p in self._all:
            p.stop()
        self._all = []

    def __enter__(self) -> KernelPool:
        self.start()
        return self

    def __exit__(self, *_: object) -> None:
        self.stop()

    def call(self, method: str, params: dict[str, Any] | None = None, timeout_s: float | None = None) -> KernelReply:
        """Run one request on a free process."""
        p = self._free.get()
        try:
            return p.call(method, params, timeout_s)
        finally:
            self._free.put(p)

    def judge(self, judgment: str, **params: Any) -> Outcome:
        """Run one judgment on a free process."""
        return self.call("judge", {"judgment": judgment, **params}).outcome

    def map(self, method: str, params: Iterable[dict[str, Any]], timeout_s: float | None = None) -> list[KernelReply]:
        """Run many requests across the pool; replies are returned in request order."""

        def one(p: dict[str, Any]) -> KernelReply:
            return self.call(method, p, timeout_s)

        with ThreadPoolExecutor(max_workers=self.size) as ex:
            return list(ex.map(one, params))
