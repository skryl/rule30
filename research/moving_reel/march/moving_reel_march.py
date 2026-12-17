"""An autonomous bit moving 13 cells west every 26 Rule 30 ticks."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


WEST = 0x3563e54
EAST = 0x800023
HEAD = 0x87
SKIP = 370517
PERIOD = 7611344


def columns():
    """Generate the common western field one temporal column at a time."""
    a, b, h = WEST, EAST, HEAD
    while True:
        yield a, b, h
        a, b, h = ((a | b) ^ (a >> 1) ^ ((h >> 12) << 25), a,
                   ((h << 1) & 8191) | (a & 1))


def check_period():
    """Verify one closing pair. Minimality is unnecessary."""
    it = columns()
    for _ in range(SKIP):
        next(it)
    first = next(it)
    for _ in range(PERIOD-1):
        next(it)
    assert next(it) == first
    return SKIP, PERIOD


def install(b, n, *, tail="0"):
    """Materialize just the initial interval needed for every sample."""
    if b not in (0, 1) or n < 0:
        raise ValueError("supply a bit and a nonnegative number of handoffs")
    lo = -39*n-64
    it = columns()
    west = "".join(str(next(it)[0] & 1) for _ in range(-13-lo))
    data = west[::-1]+f"{HEAD:013b}"[::-1]+f"{82 | (b << 3):07b}"[::-1]
    return Row(data, lo, "0", tail)


class Reading(NamedTuple):
    backend: str
    transfers: int
    site: int
    history: str


def replay(b, n, backend="auto", *, edit=None, tail="0"):
    row = install(b, n, tail=tail)
    if edit is not None and (b != 0 or not 0 <= edit < n):
        raise ValueError("an edit raises a low token before a further handoff")
    windows = [(26*k, -13*k-48, 55) for k in range(n+1)]
    windows += [(26*k+t, -13*k-14, 1) for k in range(n) for t in range(26)]
    flip = None if edit is None else (26*edit, 3-13*edit)
    name, samples = sample(row, sorted(windows), backend, flip=flip)
    hands = [s for s in samples if len(s) == 55]
    assert all(s[:48] == hands[0][:48] for s in hands)
    assert "".join(s for s in samples if len(s) == 1) == f"{WEST:026b}"[::-1]*n
    for k, s in enumerate(hands):
        value = b if edit is None or k <= edit else 1
        expected = (90 if k == 0 else 74) if value else 82
        assert int(s[48:][::-1], 2) == expected
    return Reading(name, n, 3-13*n, "".join(s[51] for s in hands))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bit", type=int, choices=(0, 1))
    parser.add_argument("transfers", type=int)
    parser.add_argument("--edit", type=int)
    parser.add_argument("--period", action="store_true")
    args = parser.parse_args()
    print(replay(args.bit, args.transfers, edit=args.edit))
    if args.period:
        print("Transient and checked period", check_period())
