"""Four-state binary transducer with an all-tick single-site Rule 30 reader."""
from collections import deque
from dataclasses import dataclass

from research.double_relay.port.double_relay_port import PERIOD, intervention
from research.double_tape_pent.overview.double_tape_pent import install as seed, table, tape
from research.double_tape_pent.five_read.double_tape_pent_five_read import column, events
from research.double_tape_pent.flash.double_tape_pent_flash import Installation
from research.general.rule30.rule30 import binary

ROWS = (
    (4, 1, 2, 3),
    (4, 1, 2, 0),
    (4, 1, 0, 3),
    (3, 4, 1, 0),
    (4, 0, 2, 3),
    (4, 3, 2, 1),
    (4, 3, 1, 2),
    (4, 3, 1, 0),
    (2, 1, 4, 3),
    (2, 1, 4, 0),
    (2, 4, 1, 3),
    (2, 4, 1, 0),
    (2, 0, 4, 3),
    (2, 3, 4, 1),
    (2, 0, 1, 3),
    (2, 3, 1, 0),
)


def output(x, y):
    return int(y in (0, 2 if x == 1 else 3 if x == 2 else 1))


@dataclass(frozen=True)
class Instruction:
    """Output truth table and next states in live label order 1,2,3,4."""
    emit: str
    move: tuple[int, ...]

    def __post_init__(self):
        if len(binary(self.emit)) != 4:
            raise ValueError("expected four output bits")
        if len(self.move) != 4 or any(q not in range(1, 5) for q in self.move):
            raise ValueError("expected four live destinations")

    def commands(self):
        row = ROWS[int(self.emit, 2)]
        # Missing input cases match Lean's natural subtraction and default 4.
        restore = tuple(self.move[row.index(q) if q in row else 3] for q in range(5))
        return tuple(range(5)), (row[0],)+row, restore


def program(steps):
    """One loading pass, three commands per step including the last handoff."""
    yield table(range(5))
    for step in steps:
        for mapping in step.commands():
            yield table(mapping)


def install(steps, state, *, backend="auto"):
    if state not in range(1, 5):
        raise ValueError("expected a live label")
    steps = tuple(steps)
    if not steps:
        raise ValueError("expected a nonempty program")
    return Installation(seed(tape(program(steps), backend), state), 10, 3*len(steps))


def pairs(hits):
    """Find x,x,y with the two fixed lags. No initial phase or triple counter."""
    history = {}
    times = deque()
    for t, y in hits:
        while times and times[0] < t-2*PERIOD:
            del history[times.popleft()]
        x = history.get(t-2*PERIOD)
        if x is not None and x == history.get(t-PERIOD) and y != x:
            yield t, x, y
        times.append(t)
        history[t] = y


def frames(hits):
    for t, x, y in pairs(hits):
        yield t, x, output(x, y)


def observe(part, *, edit=None, backend="auto"):
    """Edit is a zero-based instruction index, applied to its first packet."""
    flip = None if edit is None else intervention(3*edit+1)
    return list(frames(events(column(part.row, part.end, flip=flip, backend=backend))))


if __name__ == "__main__":
    steps = [Instruction(f"{i:04b}", (2, 3, 4, 1)) for i in range(4)]
    part = install(steps, 2)
    for edit in (None, 0):
        print("Pin change", edit, "tick / label / bit", observe(part, edit=edit))
