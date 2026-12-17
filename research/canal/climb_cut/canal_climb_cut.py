"""Find the shortest Climb patch against a fixed periodic eastern source.

The first bit of the supplied period is at site 1. Trimming a patch never
changes that phase. Samples are compared on an ordinary, unedited orbit.
"""
from argparse import ArgumentParser

from research.canal.climb.canal_climb import cycle, medium, mount
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import WALL
from research.watch_head_canal.parity.watch_head_canal_parity import fit_trace

HEADER = f"{next(cycle())[0][2]:093b}"[::-1]


def digit(i):
    """Target bit i steps back from the last header cell."""
    if i < 0:
        raise ValueError("expected a nonnegative offset")
    return HEADER[92-i] if i < 93 else WALL[(i-93) % 533]


def delay(p):
    """Number of trailing comparisons passed for an eastern period p."""
    if p <= 0:
        raise ValueError("expected a positive period")
    return next(i for i in range(12) if digit(i) != digit(i+p))


def source(period):
    return Row("", 1, period[::-1], period)


def minimum(n, period, backend="auto"):
    """Compare the final target with the evolution of the periodic row alone."""
    if n < 0:
        raise ValueError("negative cycle count")
    size, t = 107*n+93, 16*n
    name, (bits,) = sample(source(period), [(t, t+1, size)], backend)
    saved = next((i for i, b in enumerate(reversed(bits)) if b != digit(i)), size)
    width = size - saved
    assert width + len(period) >= 107*n+93-delay(len(period))
    return name, width


def install(n, period):
    """Independently trim the canonical patch, preserving the phase at site 1."""
    if n < 0:
        raise ValueError("negative cycle count")
    y = source(period)
    start = 107*n+94
    east = int(cone(y, start, start+32*n+2)[::-1], 2)
    data = mount(n, east).data
    size = len(data)
    while size and data[size-1] == period[(size-1) % len(period)]:
        size -= 1
    k = size % len(period)
    return Row(data[:size], 1, WALL, period[k:]+period[:k])


def replay(n, period, backend="auto"):
    """Check the minimum, every header and the failed one-cell trim."""
    y = source(period)
    name, width = minimum(n, period, backend)
    row = install(n, period)
    assert len(row.data) == width
    windows = [(16*j, 1, 123*j+93) for j in range(n+1)]
    _, words = sample(row, windows, backend)
    for j, actual in enumerate(words):
        field = f"{medium(123*j,16*j):0{123*j}b}"[::-1] if j else ""
        assert actual == field + HEADER
    if width:
        assert row[width] != y[width]
        last = width + 16*n
        k = (width-1) % len(period)
        short = Row(row.data[:-1], 1, WALL, period[k:]+period[:k])
        _, (v,) = sample(short, [(16*n, last, 1)], backend)
        assert v != words[-1][last-1]
    return name, width


def tight_period(n):
    """Look for a period-286 witness attaining the price bound.

    Solve on the ring backwards. A failed search is inconclusive. For n=2
    the resulting witness and its exact price are checked in Lean.
    """
    if n < 2:
        raise ValueError("the period alone exceeds the target price")
    p = 286
    z = int("".join(digit(i) for i in range(p)), 2)
    for _ in range(16*n):
        # The two unknown bits at the right must reappear at the left.
        for pair in range(4):
            prev = fit_trace([pair], z, p)
            if prev & 3 == pair:
                z = prev
                break
        else:
            raise ValueError("no predecessor along this inverse path")
    ring = f"{z:0286b}"[::-1]
    k = (-107*n-93) % p
    return ring[k:]+ring[:k]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("period", nargs="?", default="0")
    parser.add_argument("--tight", action="store_true", help="search a period-286 witness")
    args = parser.parse_args()
    if args.tight:
        args.period = tight_period(args.n)
    engine, size = replay(args.n, args.period)
    if args.tight:
        assert size + len(args.period) == 107*args.n + 82
    print(f"{engine}, {3*args.n} fresh links at tick {16*args.n}, "
          f"minimum patch {size} cells, eastern period {args.period}")
