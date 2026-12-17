"""Exact Rule 30 transport at one of three programmed counter rates."""
from argparse import ArgumentParser
from random import Random
from typing import NamedTuple

from research.general.return_loops.reflect_loop import Compiler
from research.general.packets.relay import packed
from research.general.round_trip.round_trip import PATTERN
from research.general.trit_latch.trit_latch import temporal_columns


# Numbers of holds, inverters, outward steps, glides, hops.
# Each entry is (period, regular block, first block).
ROUTES = {
    "slow": (624, (0, 2, 42, 15, 0), (2, 2, 38, 0, 8)),
    "fast": (273, (2, 1, 9, 0, 7), (1, 2, 11, 6, 0)),
    "middle": (390, (1, 1, 18, 0, 11), (4, 2, 20, 0, 0)),
}


def block(record):
    h, i, k, g, f = record
    legs = [("hold", 0)]*h + [("invert", 0)]*i
    legs[0] = (legs[0][0], k)
    return legs + [("glide", 0)]*g + [("hop", 0)]*f


def east(c, tape, k):
    for _ in range(k):
        if not tape & 1:
            raise AssertionError("lost high input")
        tape = c.emit(tape >> 1, 10, 509, 0)
    return tape


def load(c, tape, record):
    for op, k in reversed(block(record)):
        if op == "glide":
            tape = c.returning(tape, 1)
        elif op == "hop":
            tape = c.place(c.emit(tape, 14, 12375, 8080), "000110")
        else:
            tape = east(c, c.reverse(tape), k)
            if op == "hold":
                tape = c.place(c.emit(c.place(tape, "01"), 9, 342, 9), "11101")
            else:
                tape = c.place(c.emit(c.place(tape, "1"), 7, 124, 3), "100101")
    return tape


def controller(speed, n, width):
    """Low bit at the origin, next bit one site west."""
    if speed not in ROUTES or n < 1 or width < 1:
        raise ValueError("invalid flight")
    c = Compiler(width)
    a, p = temporal_columns()
    tape = packed((a + p*(1+c.width//816))[:c.width])
    period, regular, first = ROUTES[speed]
    for _ in range(n-1):
        tape = load(c, tape, regular)
    tape = load(c, tape, first)
    return east(c, c.reverse(tape), 78*n) & ((1 << width)-1)


class Flight(NamedTuple):
    duration: int
    size: int
    prefix_hits: tuple
    reports: tuple


def replay(speed, n, *, noise=None):
    """Expand only the causal cone of the sampled cells and detector."""
    if speed not in ROUTES or n < 1:
        raise ValueError("invalid flight")
    period = ROUTES[speed][0]
    duration = (780+period)*n
    end = duration+34
    offset = end+14
    width = offset+1
    tape = controller(speed, n, width)
    base = int(format(tape, f"0{width}b")[::-1], 2)
    if noise is not None:
        base |= Random(noise).getrandbits(end+1) << (width+13)
    marker = packed(PATTERN)
    results = []
    for b in (0, 1):
        x = base | (4521+4*b) << width
        hits = []
        for t in range(end+1):
            def cell(j):
                return (x >> (offset-t+j)) & 1
            if t == 0 and cell(3) != b:
                raise AssertionError("bad input")
            if t < 780*n and t % 10 == 2 and cell(t//10+1) != 1-b:
                raise AssertionError(("out", b, t))
            if 780*n < t <= duration and (t-780*n) % period == 0:
                j = 78*(n-(t-780*n)//period)+1
                if cell(j) != b:
                    raise AssertionError(("back", b, t, j))
            if x >> (offset-t-14) & 65535 == marker:
                hits.append(t)
            x ^= (x >> 1) | (x >> 2)
        before = tuple(t for t in hits if t < duration)
        after = tuple(t for t in hits if t >= duration)
        if after != (tuple(range(duration, end+1, 17)) if b else ()):
            raise AssertionError(("alarm", after))
        results.append((before, after))
    return Flight(duration, 309+144*duration, *(tuple(col) for col in zip(*results)))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("speed", choices=ROUTES)
    parser.add_argument("magnitude", type=int)
    parser.add_argument("--noise", type=int)
    args = parser.parse_args()
    print(replay(args.speed, args.magnitude, noise=args.noise))
