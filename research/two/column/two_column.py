"""A stationary eleven-site detector for a stream of four independent bits."""

from typing import NamedTuple

from research.general.orbits.orbits import rewind, sample
from research.general.rule30.rule30 import Row, binary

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


def prescribe(trace, backend="auto"):
    """Stream.encode for a finite time column followed by ones forever.

    First compute site one's response to the drive from initially blank
    positive sites. Then rewind from the alternating terminal half-row.
    """
    n = len(binary(trace))
    if backend == "auto" and n < 512:
        backend = "python"
    cells = rewind(trace, "10", 4*n+1, backend, drive_east=True)
    return Row(cells, -4*n, "01")


class Trace(NamedTuple):
    column: str
    hits: tuple[int, ...]


def replay(trials, *, extra=20, backend="auto"):
    """Uninterrupted raw orbit including the all-high idle continuation."""
    if extra < 0:
        raise ValueError("negative continuation")
    trace = wire(trials)
    row = prescribe(trace, backend)
    _, words = sample(row, ((t, -10, 11) for t in range(len(trace)+extra+1)), backend)
    return Trace("".join(w[-1] for w in words),
                 tuple(t for t, w in enumerate(words) if w == PATTERN))
