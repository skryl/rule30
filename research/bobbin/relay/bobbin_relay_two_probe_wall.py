"""Two finite sensors on a single particle in uniform motion.

The test medium is a translating marker, independent of the probes.
This comparison experiment contains no Rule 30 data. The entire table
uses a machine label, one of twelve phases and one bit.
"""

from typing import NamedTuple


W = 543348
A = 370290
L = 24686
RATES = ((1, 4), (2, 14), (2, 21), (2, 7), (4, 7), (6, 7))


class Cursor(NamedTuple):
    tick: int
    primary: int
    other: int


class Mode(NamedTuple):
    pc: int
    phase: int


def shift(motion):
    """Duration and physical site displacements, in cells."""
    a, b = (2, -1) if motion == 6 else (-RATES[motion][0], RATES[motion][1])
    r = L * (a + b)
    dt = A * (r - a)
    return Cursor(dt, dt - W * r, dt - W * (r + b - a))


def table(program, mode, bit):
    """A return value of None is a stop. Only this function chooses moves."""
    pc, phase = mode
    if phase < 6:
        return (Mode(pc, 7), 6) if bit else (mode, phase)
    if not bit:
        return Mode(pc, 6 + (phase + 1) % 6), 6
    op, *labels = program[pc]
    if op == "halt":
        return None
    if op == "incX":
        return Mode(labels[0], 1), 1
    if op == "incY":
        return Mode(labels[0], 2), 2
    if op == "decX":
        return (Mode(labels[1], 3), 3) if phase % 2 else (Mode(labels[0], 4), 4)
    if op == "decY":
        return (Mode(labels[1], 3), 3) if phase % 3 else (Mode(labels[0], 5), 5)
    raise ValueError(op)


def particle(n, tick):
    return W * n - (W - A) * tick // A


def trace(program, n, entry=0):
    """Yield each observation before acting on it, without skipping any."""
    cursor = Cursor(0, 0, 0)
    mode = Mode(entry, 0)
    while True:
        site = cursor.primary if mode.phase < 6 else cursor.other
        bit = site == particle(n, cursor.tick)
        yield cursor, mode, bit
        action = table(program, mode, bit)
        if action is None:
            return
        mode, motion = action
        dt, dx, dy = shift(motion)
        cursor = Cursor(cursor.tick + dt, cursor.primary + dx, cursor.other + dy)


def visits(program, n, entry=0):
    """Diagnostic readout of the turn points, separate from the controller."""
    for i, (point, mode, bit) in enumerate(trace(program, n, entry)):
        if bit and mode.phase >= 6:
            gap = point.other - point.primary
            assert gap > 0 and gap % (2 * W) == 0
            yield i, point, mode, gap // (2 * W)


EXAMPLE = (("decX", 1, 3), ("incY", 2), ("decY", 3, 0), ("halt",))


if __name__ == "__main__":
    for i, pos, state, word in visits(EXAMPLE, 2):
        print("moves", i, "label", state.pc, "distance units", word, pos)
