"""Program the live comparison by putting each enable in its first bead.

Each enable is a literal cell one tick before its test. An optional
one-site flip at a fixed test address changes the full future orbit.
See Rule30.DoubleLiveRouteSwitched and README.md.
"""

from dataclasses import dataclass

from research.double.live.double_live import TICKS, seed, unary
from research.general.orbits.orbits import sample
from research.two.program.two_program import DETECTOR

TEST = 3 * TICKS
DEPTH = 3 * TEST


def train_x(masks, x):
    """Each depth supplies (less, equal, greater), independently of Y."""
    beads = unary(x) + "0"
    if len(masks) < x + 1:
        raise ValueError("expected a program through depth x")
    out = []
    for n in range(x + 1):
        bits = masks[n]
        if len(bits) != 3 or any(v not in (False, True) for v in bits):
            raise ValueError("expected triples of Boolean enables")
        lt, eq, gt = map(int, bits)
        following = beads[n+1]
        out.append(f"{lt}{following}1{eq}{following}1{gt}0{following}")
    return "".join(out)


def train_y(y):
    """No access to X or to the program."""
    beads = unary(y) + "0"
    return "".join(f"{v}001{v}01{v}0" for v in beads[1:])


def install(masks, x, y, word=0):
    # Job.bound uses this shared length only for blank padding.
    size = 9*(x+y+1)
    return seed(train_x(masks, x).ljust(size, "0"), train_y(y).ljust(size, "0"), word)


def address(n, slot):
    """Physical tick and site for a write. Slots 0, 1, 2 mean <, =, >."""
    if n < 0 or slot not in range(3):
        raise ValueError("expected a depth and a slot from 0 through 2")
    return DEPTH*n + TEST*slot + 58, 1


@dataclass(frozen=True)
class Replay:
    enables: tuple
    hits: tuple


def replay(row, depths, backend="auto", *, flip=None):
    """Read all sites of the literal detector at every tick.

    Optional flip=(depth,slot) changes one site immediately after that
    enable is read. The masks in the result show the original reads.
    """
    if depths < 1:
        raise ValueError("expected at least one depth")
    edit = address(*flip) if flip is not None else None
    if edit is not None and edit[0] >= depths*DEPTH:
        raise ValueError("edit lies outside the observation")
    windows = ((t, -126, len(DETECTOR)) for t in range(depths*DEPTH))
    _, raw = sample(row, windows, backend, flip=edit)
    enables = tuple(tuple(raw[address(n, slot)[0]][127] == "1" for slot in range(3))
                    for n in range(depths))
    return Replay(enables, tuple(t for t, strip in enumerate(raw) if strip == DETECTOR))
