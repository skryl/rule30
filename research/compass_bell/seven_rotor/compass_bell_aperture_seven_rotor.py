"""Check repeated single-cell diagnostics on one fixed Rule 30 installation."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.compass_bell.seven_anchor.compass_bell_aperture_seven_anchor import initial
from research.compass_bell.seven_edge.compass_bell_aperture_seven_edge import PERIOD
from research.compass_bell.seven_octo.compass_bell_aperture_seven_octo import DELAY, encode as patch
from research.compass_bell.seven_socket.compass_bell_aperture_seven_socket import TABLE
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row


PROGRAMS = (
    0x1dff97fddfc, 0x1fdc9ebfffc, 0x1bca9ebfffc, 0x0feee8d7ffc,
    0x1df77c8bffc, 0x1feee8d7ffc, 0x1bff97fddfc, 0x0fdc9ebfffc,
)


class Report(NamedTuple):
    visits: tuple[tuple[int, int, int], ...]
    first: int | None
    last_tick: int


def read_time(n, k):
    if k < 0 or n < 2*k+7:
        raise ValueError("expected k >= 0 and n >= 2k+7")
    return 149+70*n-84*k


@lru_cache(maxsize=24)
def rail(n, k, gate):
    if gate not in range(8):
        raise ValueError("expected a three-bit program")
    pulses = [int(i % 7 != 0) for i in range(read_time(n, k))]
    pulses.extend((PROGRAMS[gate] >> i) & 1 for i in range(41))
    pulses.append(0)
    size = 6*len(pulses)
    data = bytearray([85])*((size+7)//8)
    for q in reversed(pulses):
        for i in range(len(data)):
            q, data[i] = TABLE[q][data[i]]
    return "".join(f"{x:08b}"[::-1] for x in data)[:size][::-1]


def encode(n, k, gate, a, b, c):
    """Only the target count, selector, distance and three bits enter this row."""
    left = rail(n, k, gate)
    return Row(left+patch(n, a, b, c).data, 1-len(left), "10", PERIOD)


def source(n, k, gate, a, b, c):
    return initial(encode(n, k, gate, a, b, c), 6*(read_time(n, k)+42), n+2)


def replay(n, k, gate, a, b, c, choices="", *, skip=0):
    """Apply the listed diagnostics to a copy, checking 01 at every tick."""
    if skip < 0 or n < skip+2*len(choices)+2*k+7 or set(choices)-{"0", "1"}:
        raise ValueError("expected binary choices and n >= skip+2*length+2k+7")
    d = read_time(n, k)
    row = encode(n, k, gate, a, b, c)
    state = a+2*b+4*c
    t = DELAY[state]+280+70*skip
    j = 15*(n-6-skip)+18
    visits = []
    events = {}
    requests = {}
    for bit in choices:
        events[t] = j, bit
        requests[t+55] = j-17, int(bit)
        j -= 30
        t += 56 if bit == "1" else 140
    end = d+96
    x = int(cone(row, -end, end+2)[::-1], 2)
    mask = (1 << (2*end+2))-1
    first = None
    for t in range(end+1):
        if t in requests:
            i, changed = requests[t]
            pair = (x >> (end+i)) & 3
            if pair != 2*(1-changed):
                raise AssertionError(("bad generated veto", t, i, changed, pair))
        if t in events:
            j, bit = events[t]
            if not ((x >> (end+j)) & 1):
                raise AssertionError(("expected a one", t, j))
            visits.append((t, j, int(bit)))
            if bit == "1":
                x ^= 1 << (end+j)
        if first is None and (x >> end) & 3 == 2:
            first = t
        x = ((x << 1) ^ (x | (x >> 1))) & mask
    count = choices.count("1")
    tie = ((gate & 1) and c and (a == b)) ^ ((gate >> 1) & 1)
    if count > k:
        expected = DELAY[state]+70*n-84*count
    else:
        yes = tie if count == k else gate & 4
        expected = d+41 if yes else None
    if first != expected:
        raise AssertionError((state, n, k, gate, choices, first, expected))
    return Report(tuple(visits), first, end)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("choices", nargs="?", default="0101")
    parser.add_argument("--n", type=int, default=22)
    parser.add_argument("--k", type=int, default=2)
    parser.add_argument("--gate", type=int, default=4)
    parser.add_argument("--skip", type=int, default=0)
    args = parser.parse_args()
    print(replay(args.n, args.k, args.gate, 1, 1, 1, args.choices, skip=args.skip))
