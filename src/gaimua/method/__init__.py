"""The method calculus on the orchestration side (ring R3; M2.6, specification extension MCL).

The skeletons, the role-substitute registry and every decision about them are Lean (`GaiMua.Core.Method`): whether
an instance is certified is decided by the kernel (`method.check`), whether a role is a gap and whether a campaign
may start by ring R1 (`method.gap`). This package loads the registry the kernel exports (`registry.json`, generated
by `tools/method_registry.py`, never edited), calls the kernel, and sequences the judgments of a campaign, the toy
stage first. It decides nothing, and it holds no store writer and no signing key (import-linter contract).
"""

from gaimua.method.campaign import CampaignRecord, run_toy_first
from gaimua.method.client import MethodClient
from gaimua.method.registry import Binding, Entry, Registry, Role, Skeleton, World, load

__all__ = [
    "Binding",
    "CampaignRecord",
    "Entry",
    "MethodClient",
    "Registry",
    "Role",
    "Skeleton",
    "World",
    "load",
    "run_toy_first",
]
