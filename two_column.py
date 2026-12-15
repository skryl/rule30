"""A stationary eleven-site detector for a stream of four independent bits."""

from typing import NamedTuple

from orbits import sample
from rule30 import Row, binary

PATTERN = "11101010101"


class Trial(NamedTuple):
    on: bool
    a: bool
    b: bool
    c: bool
    d: bool

    def word(self):
        if not self.on:
            return "1"*13
        return "01"+"1".join(str(int(b)) for b in self[1:])+"1001"


IDLE = Trial(False, False, False, False, False)


def wire(trials):
    return "".join(t.word() for t in trials)


def prescribe(trace):
    """Stream.encode for a finite time column followed by ones forever.

    Pack time in increasing bit positions. Positive sites start blank.
    Site 1 is forced low after nine high driver ticks. Further ones
    keep this neighbor low. The inverse uses only the given trace.
    """
    n = len(binary(trace))
    state = right = 0
    for t, bit in enumerate(trace+"1"*9):
        right |= (state & 1) << t
        state = ((state << 1) | int(bit)) ^ (state | (state >> 1))
    assert state & 3 == 2
    center = int("1"*(3*n+1)+trace[::-1], 2)
    seed = bytearray(4*n+1)
    for i in range(4*n, -1, -1):
        seed[i] = 48+(center & 1)
        center, right = (center >> 1) ^ (center | right), center
    return Row(seed.decode(), -4*n, "01")


class Trace(NamedTuple):
    column: str
    hits: tuple[int, ...]


def replay(trials, *, extra=20, backend="auto"):
    """Uninterrupted raw orbit including the all-high idle continuation."""
    if extra < 0:
        raise ValueError("negative continuation")
    trace = wire(trials)
    row = prescribe(trace)
    _, words = sample(row, ((t, -10, 11) for t in range(len(trace)+extra+1)), backend)
    return Trace("".join(w[-1] for w in words),
                 tuple(t for t, w in enumerate(words) if w == PATTERN))
