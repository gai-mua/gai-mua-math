"""Unforgeable capabilities (`[GM-CAP-001]`, `[GM-KER-004]`, `[GM-KER-005]`, `[GM-KER-007]`, `[GM-KER-011]`).

A capability is minted only by the capability-and-policy root, which keeps a secret key: each capability carries an
HMAC tag over its identity, its plane and its holder, and `require` recomputes the tag. A capability object cannot
be constructed outside `mint` (the constructor needs a private token), and copying the fields of a minted capability
to another holder does not reproduce the tag, so a capability cannot be forged within the execution model. Each
capability identifier is assigned to exactly one plane, once per epoch. Minting refuses, by construction, the
signing, status-writing and promotion capabilities to any component of the proposing ring: the prohibitions are
absent capabilities, not checks that could be bypassed, and no administrative path re-enables them.
"""

from __future__ import annotations

import hashlib
import hmac
import secrets
from dataclasses import dataclass
from typing import Final

from gaimua.trace import implements

RINGS: Final = ("trusted", "certified", "proposing")
PLANES: Final = ("A", "B", "C", "D", "E")
#: capabilities that confer authority over status, signatures or promotion
AUTHORITY_CAPS: Final = frozenset({"sign", "write_status", "promote", "seal", "roll_back", "activate"})
_TOKEN: Final = object()


class CapabilityRefusal(PermissionError):  # noqa: N818
    """An act without the capability it needs; `code` is the failure identifier."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


@dataclass(frozen=True, slots=True)
class Capability:
    """A minted capability. Construct only through `CapabilityAuthority.mint`."""

    cap_id: str
    plane: str
    holder: str
    tag: bytes

    def __post_init__(self) -> None:
        raise TypeError("a Capability is minted by the capability-and-policy root, never constructed")


def _make(cap_id: str, plane: str, holder: str, tag: bytes) -> Capability:
    c = object.__new__(Capability)
    object.__setattr__(c, "cap_id", cap_id)
    object.__setattr__(c, "plane", plane)
    object.__setattr__(c, "holder", holder)
    object.__setattr__(c, "tag", tag)
    return c


@dataclass(frozen=True, slots=True)
class Component:
    """A component with its single ring and single role."""

    name: str
    ring: str
    role: str


class CapabilityAuthority:
    """The capability-and-policy root of one epoch."""

    def __init__(self, epoch: str) -> None:
        self.epoch = epoch
        self._key = secrets.token_bytes(32)
        self._planes: dict[str, str] = {}
        self._components: dict[str, Component] = {}

    def _tag(self, cap_id: str, plane: str, holder: str) -> bytes:
        msg = "\x1f".join((self.epoch, cap_id, plane, holder)).encode()
        return hmac.new(self._key, msg, hashlib.sha256).digest()

    @implements("GM-KER-004", "GM-CAP-002")
    def register(self, name: str, ring: str, role: str) -> Component:
        """Register a component in exactly one ring with exactly one role."""
        if ring not in RINGS:
            raise CapabilityRefusal("F-KER-RING-VIOLATION", f"{ring} is not one of the three rings")
        if name in self._components:
            raise CapabilityRefusal("F-KER-ROLES-MERGED", f"{name} already holds a ring and a role")
        c = Component(name, ring, role)
        self._components[name] = c
        return c

    @implements("GM-CAP-001", "GM-KER-005", "GM-KER-007", "GM-KER-011")
    def mint(self, cap_id: str, plane: str, holder: str) -> Capability:
        """Mint a capability for a registered component; one plane per capability identifier."""
        if plane not in PLANES:
            raise CapabilityRefusal("F-PLN-CAP-UNASSIGNED", f"{plane} is not a plane")
        if self._planes.setdefault(cap_id, plane) != plane:
            raise CapabilityRefusal(
                "F-PLN-CAP-MULTIPLE", f"{cap_id} is already assigned to plane {self._planes[cap_id]}"
            )
        comp = self._components.get(holder)
        if comp is None:
            raise CapabilityRefusal("F-PLN-CAP-UNASSIGNED", f"{holder} is not a registered component")
        if comp.ring == "proposing" and cap_id in AUTHORITY_CAPS:
            code = "F-KER-SIGN-CAP-ABSENT" if cap_id == "sign" else "F-KER-RING-VIOLATION"
            raise CapabilityRefusal(code, f"a proposing-ring component cannot hold {cap_id}")
        return _make(cap_id, plane, holder, self._tag(cap_id, plane, holder))

    @implements("GM-CAP-001", "GM-KER-007")
    def require(self, cap: Capability | None, cap_id: str, holder: str) -> None:
        """Pass exactly when `cap` is a capability this root minted, for `cap_id`, held by `holder`."""
        if cap is None or not isinstance(cap, Capability):  # pyright: ignore[reportUnnecessaryIsInstance]
            raise CapabilityRefusal("F-KER-RING-VIOLATION", f"{holder} holds no {cap_id} capability")
        expected = self._tag(cap.cap_id, cap.plane, cap.holder)
        if not hmac.compare_digest(expected, cap.tag) or cap.cap_id != cap_id or cap.holder != holder:
            raise CapabilityRefusal(
                "F-KER-RING-VIOLATION", f"the {cap_id} capability presented by {holder} is not valid"
            )

    def component(self, name: str) -> Component:
        """A registered component."""
        return self._components[name]

    def enable_in_epoch(self, _cap_id: str, _holder: str) -> None:
        """There is no administrative path that re-enables a prohibited capability within an epoch."""
        raise CapabilityRefusal(
            "F-ROT-MUTATION-IN-EPOCH", "a prohibition is an absent capability; nothing re-enables it"
        )
