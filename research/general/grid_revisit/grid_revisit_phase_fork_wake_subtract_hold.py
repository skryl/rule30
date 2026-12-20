"""A moving two-cell register tests zero wait and retains the full delay."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_route as route
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@cache
def _base(width):
    # The nominal western target is blank forever. Only the first
    # width cells can reach the requested samples.
    return route.prefix(0, "0"*width)


def install(k, c, width):
    """Exact initial core from J-width east. All k and c share the west."""
    if k < 0 or c not in (0, 1) or width < 0:
        raise ValueError("expected nonnegative k and width and a control bit")
    row = route.install(k, c, "")
    return Row(_base(width)+row.data, route.J-width, right=row.right)


def _run(x, pairs, depth):
    mask = (1 << depth)-1
    for a in pairs:
        x ^= ((x << 1 | a & 1) | (x << 2 | ((a & 1) << 1) | (a >> 1))) & mask
    return x


def _pairs(pad):
    a, b, n = route._guide(pad)
    return tuple((a >> i & 1)+2*(b >> i & 1) for i in range(n))


def front(k, width):
    """Compute the serial input in the launch frame by packed activation."""
    if k < 0 or width <= 0:
        raise ValueError("positive width and nonnegative wait required")
    x = int(route._rewind(route._guide(route.SINGLE), "0"*width), 2)
    clock = route.receiver()[1]
    cycle = tuple(clock[(603+route.due(0)+i) % 68] for i in range(68))
    for _ in range(540*k):
        x = _run(x, cycle, width)
    return _run(x, _pairs(route.SINGLE), width)


def taps(count, width=64):
    """First differing rays for delays 1, 2, 4, ..."""
    if count < 0:
        raise ValueError("negative tap count")
    out = []
    for i in range(count):
        x = front(1 << i, width)
        while x == 0:
            width *= 2
            x = front(1 << i, width)
        out.append((x & -x).bit_length()-1)
    return tuple(out)


def shift(x, depth):
    return (x ^ ((x << 1) | (x << 2))) & ((1 << depth)-1)


def expected(k, ticks):
    """Serial operand pairs, in chronological and physical site order."""
    depth = 2*(ticks+1)
    x = front(k, depth)
    out = []
    for i in range(ticks+1):
        out.append(f"{x >> (2*i) & 3:02b}")
        x = shift(x, depth)
    return tuple(out)


@dataclass(frozen=True)
class Trace:
    engine: str
    launch: int
    site: int
    data: tuple[str, ...]
    live: tuple[str, ...]
    next_pair: tuple[str, ...]
    third: tuple[str, ...]

    @property
    def change(self):
        return next((i for i, q in enumerate(self.live) if q != self.live[0]), None)


def replay(k, c, ticks=16, *, edit=None, backend="auto"):
    """Sample one ordinary orbit, optionally flipping the held bit once."""
    if ticks < 0 or (edit is not None and not 0 <= edit <= ticks):
        raise ValueError("invalid trace length or edit")
    row = install(k, c, 2*(ticks+1))
    launch = route.date(k)
    site = route.J+launch
    windows = [(launch+t, site-t-2, 8) for t in range(ticks+1)]
    flip = None if edit is None else (launch+edit, site-edit+1)
    engine, words = sample(row, windows, backend, flip=flip)
    parts = [tuple(w[i:i+2] for w in words) for i in range(0, 8, 2)]
    return Trace(engine, launch, site, *parts)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, help="extra idle cycles of 36720 ticks")
    parser.add_argument("c", type=int, choices=(0, 1))
    parser.add_argument("--ticks", type=int, default=16)
    parser.add_argument("--edit", type=int)
    args = parser.parse_args()
    trace = replay(args.k, args.c, args.ticks, edit=args.edit)
    print(trace.engine, "launch", trace.launch, "site", trace.site, "first change", trace.change)
    print("tick       site       operand  live  second  third")
    for t, cells in enumerate(zip(trace.data, trace.live, trace.next_pair, trace.third)):
        print(f"{t:4d} {trace.site-t:10d}         " + "     ".join(cells))
