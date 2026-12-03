"""The kernel's method judgments: `method.library`, `method.gap` and `method.check`."""

from __future__ import annotations

from collections.abc import Sequence
from typing import Any

from gaimua.kernel_client import KernelProcess
from gaimua.kernel_client.process import KernelReply
from gaimua.trace import implements


def _without(pairs: Sequence[tuple[str, str]]) -> list[dict[str, str]]:
    return [{"world": w, "role": r} for w, r in pairs]


class MethodClient:
    """Thin wrappers; every reply is the kernel's, with its consistency hash and request digest."""

    def __init__(self, kernel: KernelProcess) -> None:
        self.kernel = kernel

    def library(self) -> KernelReply:
        """The skeleton library, the worlds, the bindings and the entries of the pinned environment."""
        return self.kernel.call("method.library")

    def gap(
        self,
        skeleton: str,
        world: str,
        *,
        toy_world: str | None = None,
        toy_receipt: str | None = None,
        without: Sequence[tuple[str, str]] = (),
    ) -> KernelReply:
        """The plan of `skeleton` in `world`, its gaps and their rising-sea manifests.

        With a toy world, also the transfer plan and the decision on starting the campaign; `without` removes
        registry entries, given as (world, role).
        """
        p: dict[str, Any] = {"skeleton": skeleton, "world": world}
        if toy_world is not None:
            p["toy_world"] = toy_world
        if toy_receipt is not None:
            p["toy_receipt"] = toy_receipt
        if without:
            p["without"] = _without(without)
        return self.kernel.call("method.gap", p)

    @implements("GM-MCL-006")
    def check(
        self,
        skeleton: str,
        world: str,
        *,
        budget: int = 8,
        certificates: Sequence[str] | None = None,
        without: Sequence[tuple[str, str]] = (),
    ) -> KernelReply:
        """Substitute search in ring R2 and the kernel's check of every assembled instance, within `budget`."""
        p: dict[str, Any] = {"skeleton": skeleton, "world": world, "budget": budget}
        if certificates is not None:
            p["certificates"] = list(certificates)
        if without:
            p["without"] = _without(without)
        return self.kernel.call("method.check", p, timeout_s=600.0)
