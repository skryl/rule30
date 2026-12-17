#!/usr/bin/env python3
"""One geometric marker, two isolated stock edits and a westbound response."""

from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.compass.overview.compass import stock
from research.double_relay.guard.double_relay_guard import _back
from research.double_tape.overview.double_tape import _natural, _stock
from research.general.orbits.orbits import cone, sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row


# Tick count, consumed rays and increment.
SHIFTS = {"+": (2210, 2090, 1), "=": (1200, 1080, 0), "-": (190, 70, -1)}
SINGLE = 512  # ray -7
PULSE = 677   # rays -16, -14, -11, -9 and -7
CASES = tuple(product(range(2), repeat=2))


def program(commands, end="", backend="auto"):
    """Finite lower material. This does not read the count or the upper tail."""
    if set(commands)-SHIFTS.keys() or set(end)-set("01"):
        raise ValueError("expected commands from +=- and a binary continuation")
    lower = end
    for c in reversed(commands):
        t, w, _ = SHIFTS[c]
        edge = "".join(str(stock(-w, u)+2*stock(1-w, u)) for u in range(101))
        lower = _back(lower, t, edge, backend)+_stock(-w, w)
    return lower


class Step(NamedTuple):
    tick: int
    site: int
    count: int
    flag: int


def counter(c, commands, end="", tail="", backend="auto"):
    """Check the full prefix at every exit and the restored continuation."""
    _natural(c)
    if set(tail)-set("01"):
        raise ValueError("expected a binary tail")
    lower = program(commands, end, backend)
    row = Row(lower+_stock(0, 99+101*c)+"01"+tail, -len(lower))
    t = j = 0
    windows, counts = [], []
    for op in commands:
        ticks, _, delta = SHIFTS[op]
        t += ticks
        j += 120
        c += delta
        if c < 0:
            raise ValueError("debit requires a positive count")
        counts.append(c)
        windows.append((t, j, 101+101*c))
    if end:
        windows.append((t, j-len(end), len(end)))
    if not windows:
        return []
    raw = sample(row, windows, backend)[1]
    if end:
        assert raw.pop() == end
    out = []
    for (u, site, _), amount, data in zip(windows, counts, raw):
        assert data == _stock(0, 99+101*amount)+"01"
        assert data[99:101] == ("11" if amount else "01")
        out.append(Step(u, site+99, amount, int(data[99])))
    return out


def flight(n, p, q, mask=SINGLE):
    """Input p toggles the west defect. Input q toggles the east marker."""
    _natural(n)
    if p not in (0, 1) or q not in (0, 1) or mask not in (SINGLE, PULSE):
        raise ValueError("expected two bits and one of the two pulse masks")
    stop = 909*n
    data = list(_stock(-16, stop+16))
    edits = (p*mask) ^ (q << (stop+14))
    while edits:
        i = (edits & -edits).bit_length()-1
        data[i] = "1" if data[i] == "0" else "0"
        edits &= edits-1
    return Row("".join(data), -16, _stock(-117, 101)[::-1], _stock(stop, 101))


def gates(n, mask=SINGLE, backend="auto"):
    """Rows are the 00, 01, 10 and 11 input trials. Read direct physical sites."""
    _natural(n)
    t = 1010*n
    windows = [(t+4, t-4, 1), (t+5, t-5, 1), (t+6, t-4, 1),
               (t+7, t-7, 1), (t+7, t-4, 1), (t+8, t-6, 2)]
    return tuple(tuple(sample(flight(n, p, q, mask), windows, backend)[1])
                 for p, q in CASES)


def onset(n):
    """Find the first nonlinear site by evolving all four exact cones.

    No joint effect is possible on or above ray -6, or farther west
    than the lower edge of the west defect's light cone.
    """
    _natural(n)
    through = 1010*n+4
    low, stop = -16-2*through, -6+2*through
    cut = (1 << (-6-low))-1
    states = [packed(cone(flight(n, p, q), low, stop)) for p, q in CASES]
    for t in range(through+1):
        a, b, c, d = states
        joint = (a ^ b ^ c ^ d) & cut
        if joint:
            return t, low+t+(joint & -joint).bit_length()-1
        states = [x ^ (x >> 1 | x >> 2) for x in states]
    raise AssertionError("missing nonlinear response")


def echo(k, backend="auto"):
    """Replay the local encounter (n=0) through k west steps.

    Lean lifts the same observation to remote contacts by a proved
    recurrence. The remote time bound need not be simulated here.
    """
    _natural(k)
    windows = [(361+41*i, -75-6*i, 25) for i in range(k+1)]
    samples = [sample(flight(0, p, q, PULSE), windows, backend)[1] for p, q in CASES]
    for a, b, c, d in zip(*samples):
        assert a == b == d == _stock(0, 25)
        assert packed(c) == 20123965
    return list(zip(windows, *samples))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=4)
    parser.add_argument("--steps", type=int, default=5)
    args = parser.parse_args()
    print("first nonlinear tick and site", onset(args.n))
    for (p, q), a, b in zip(CASES, gates(args.n), gates(args.n, PULSE)):
        print(p, q, "single NAND", a[2], "pulse pair", b[3], b[4])
    for (u, j, _), _, _, solo, both in echo(args.steps):
        print("west", u, j, solo, both)


if __name__ == "__main__":
    main()
