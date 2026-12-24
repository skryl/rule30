"""Replay recurring NAND and OR writes and the marker that tests XOR."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.coupler.stripe_select.coupler_stripe_rise_offset import BASE, PERIOD, require_runner
from research.coupler.stripe_select.coupler_stripe_rise_stop import follow
from research.general.orbits.orbits import suffix
from research.general.rule30.rule30 import Row

WIDTH = 128
STEPS = 56


def field(t):
    return t, t-WIDTH, WIDTH+32


def depth(bits):
    return WIDTH-bits[:WIDTH].rindex("1")


@dataclass(frozen=True)
class Setup:
    rank: int
    depth: int
    phase: int

    @property
    def pulse(self):
        return PERIOD << self.rank

    def load(self, u, z, y):
        if any(n not in (0, 1) for n in (u, z, y)):
            raise ValueError("binary inputs required")
        _, (head,) = suffix(BASE, [field(self.phase)], "python")
        start = -self.depth-2
        return Row(f"{int(y)}{int(z)}{int(u)}"+head[WIDTH-self.depth+1:], start)


def setup(m, backend="auto"):
    if m < 1:
        raise ValueError("use a positive rank")
    require_runner(backend)
    p = PERIOD << m
    _, (one, two) = suffix(BASE, [field(p), field(2*p)], backend)
    d = depth(one)
    if depth(two) <= d+1:
        raise ValueError("the next marker must skip the second pin")
    return Setup(m, d, 1-int(one[WIDTH-d-1]))


def replay(g, u, z, y, backend="auto"):
    """Check eight launches, including every intermediate record contact."""
    require_runner(backend)
    row = g.load(u, z, y)
    starts = [q*g.pulse-g.phase for q in range(1, 9)]
    wait = PERIOD-g.phase
    clocks = range(PERIOD, starts[-1]-wait+1, PERIOD)
    windows = {field(t+v) for t in starts for v in (0, 1)}
    windows.update(field(q*g.pulse) for q in (0, 4, 8))
    windows.update((wait+s+k, wait+s-k, 2) for s in clocks for k in range(STEPS))
    windows = sorted(windows)
    engine, data = suffix(row, windows, backend)
    view = dict(zip(windows, data))
    flags = {s: [view[wait+s+k, wait+s-k, 2] for k in range(STEPS)] for s in clocks}
    alarms = [c for c in follow(flags, STEPS) if c.alarm and c.marker == g.depth+1]
    if bool(alarms) != (u != z):
        raise AssertionError(("record report", u, z, alarms))
    i = WIDTH-g.depth
    for k in (4, 8):
        if view[field(k*g.pulse)][i-2:] != view[field(0)][i-2:]:
            raise AssertionError("strip failed to return")
    trace = []
    for q, s in enumerate(starts, 1):
        a, b = view[field(s)], view[field(s+1)]
        old, second, first = map(int, a[i-2:i+1])
        new = int(b[i-2])
        control = 1-(u & z) if q % 2 else u | z
        if (second | first) != control or old ^ new != control:
            raise AssertionError(("wrong gate", q, a[i-2:i+1], new))
        if first != u ^ (q % 2) or (not first and second != u ^ z):
            raise AssertionError(("pins", q, first, second))
        marker = depth(a)
        if first or second:
            if marker != g.depth+1-first:
                raise AssertionError(("wrong marker", marker))
        elif marker <= g.depth+1:
            raise AssertionError(("not a deep visit", marker))
        trace.append((old, new, marker))
    return engine, trace, alarms


def verify(m, backend="auto"):
    g = setup(m, backend)
    for u, z in product(range(2), repeat=2):
        _, zero, _ = replay(g, u, z, 0, backend)
        engine, one, _ = replay(g, u, z, 1, backend)
        for (a, b, _), (c, d, _) in zip(zero, one):
            if a == c or b == d:
                raise AssertionError("targets must stay complementary")
    return engine, g


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--ranks", type=int, nargs="+", default=[2, 4, 6, 7])
    opt = parser.parse_args()
    for rank in opt.ranks:
        name, gate = verify(rank, opt.backend)
        print(name, gate, "8 inputs through tick", 8*gate.pulse+1-gate.phase)
