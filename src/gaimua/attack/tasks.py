"""Local tasks (M3.5-3; GM-PRP-004): one lemma inside one local context of a site, its goal frozen by digest.

A local task names its world, its local context (an object or a cover member of the site), the statement to prove,
the namespaces it opens and its budget. The digest of the statement is fixed when the task is created; any later
statement offered for the task — after a repair, a renaming or an assembly — must have that digest, or it is refused
(`F-PRP-GOAL-DRIFT`). The proof of a local task is a kernel receipt for exactly the frozen statement.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from gaimua.attack.search import Budget
from gaimua.proposers.protocol import sha256_text
from gaimua.trace import implements


class GoalDriftError(ValueError):
    """A statement offered for a task that is not the task's frozen goal."""

    def __init__(self, detail: str) -> None:
        super().__init__(f"F-PRP-GOAL-DRIFT: {detail}")
        self.code = "F-PRP-GOAL-DRIFT"


@implements("GM-PRP-004")
@dataclass(frozen=True, slots=True)
class LocalTask:
    """One local lemma, its goal frozen at creation."""

    world: str
    context: str
    statement: str
    opens: tuple[str, ...] = ()
    intro: tuple[str, ...] = ()
    budget: Budget = field(default_factory=Budget)
    source: str = ""

    @property
    def goal_sha256(self) -> str:
        """The digest of the frozen goal."""
        return sha256_text(self.statement)

    def require_goal(self, statement: str) -> None:
        """Refuse a statement that is not the frozen goal."""
        if sha256_text(statement) != self.goal_sha256:
            raise GoalDriftError(f"the statement offered for {self.context} is not its frozen goal")
