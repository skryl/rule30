"""A single exposed cell drives a stationary period-thirteen receiver."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.compass_bell_seven_sound.rivet_tally.compass_bell_aperture_seven_sound_rivet_tally import Clock, Observation
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS

WORD = 0x13010637D00B11CD
WEST = "".join(str(c >> 8 & 1) for c in COLUMNS)


def base(t, n):
    if t < 0 or n < 0:
        raise ValueError("negative time or distance")
    return 41*(t+34+13*(n+1))


def first(t, n):
    return t+37+129*(base(t, n)//41)+1


def packed(x, p, width):
    return int("".join(str(x[i]) for i in range(p+width-1, p-1, -1)) or "0", 2)


def shift(v):
    return v ^ ((v >> 1) | (v >> 2))


def mask(word, width, ticks):
    """One-bit logic with unknown cells outside the supplied word."""
    known = (1 << width)-1
    for _ in range(ticks):
        a, b = known >> 1, known >> 2
        known &= (a & b) | (a & (word >> 1)) | (b & (word >> 2))
        word = shift(word)
    return word & known, known


@lru_cache(maxsize=None)
def _prior(v, edge, size):
    w = 0
    for k in reversed(range(size)):
        c = (v >> k & 1) ^ int(bool(edge))
        w |= c << k
        edge = (edge << 1 & 2) | c
    return w, edge


def prior(v, edge, width):
    """Invert from high to low, given two previous cells on the east."""
    out = 0
    while width:
        size = min(width, 8)
        width -= size
        w, edge = _prior((v >> width) & 255, edge, size)
        out |= w << width
    return out


def fit(v, width, x, ticks):
    """Pull a terminal word back along an unmodified eastern frontier."""
    edges = []
    for _ in range(ticks):
        edges.append(x & 3)
        x = shift(x)
    for edge in reversed(edges):
        v = prior(v, edge, width)
    return v


@lru_cache(maxsize=32)
def panel(t):
    width = 40*t+1363
    v = int("".join(str(COLUMNS[i % 533] >> 6 & 1) for i in range(width-1)), 2)
    return fit(v, width, WORD, 32) | (WORD << width), width+64


def board(x, d, t, n):
    """Submit source cell (d,t), leaving every source site >= d-t unchanged."""
    m = base(t, n)+34
    start = 533*(n+1)+1
    v, width = panel(t)
    if start+width != m-t:
        raise AssertionError("frontier")
    p = d-t
    patch = fit(v, width, packed(x, p, 2*t), t)
    suffix = max(p, x.start+len(x.data))
    data = f"{patch:0{width}b}"[::-1]+"".join(str(x[i]) for i in range(p, suffix))
    tail = "".join(str(x[i]) for i in range(suffix, suffix+len(x.right)))
    return Row(data, start, WEST, tail)


class Result(NamedTuple):
    pin: int
    contact: int
    launch: int
    clock: Observation


def replay(initial, t, n, *, through=None, flip=False):
    """Raw rule only after installation. A flip is a separate intervention."""
    b = base(t, n)
    if through is None:
        through = first(t, n)+19
    if through < t+37:
        raise ValueError("include the launch tick")
    lo = -11-through
    row = packed(initial, lo, b+35+through-lo)
    receiver = Clock()
    for i in range(through+1):
        if i == t:
            if flip:
                row ^= 1 << (b+34-lo)
            pin = row >> (b+34-lo) & 1
        if i == t+32:
            contact = row >> (b+1-lo) & ((1 << 21)-1)
        if i == t+37:
            launch = row >> (b+1-lo) & 65535
        receiver.step(i, row >> (-11-lo))
        row = (row << 1) ^ (row | (row >> 1))
    return Result(pin, contact, launch, receiver.result())


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--site", type=int, default=0)
    parser.add_argument("--time", type=int, default=0)
    parser.add_argument("--distance", type=int, default=0)
    parser.add_argument("--tail", default="0")
    parser.add_argument("--flip", action="store_true")
    args = parser.parse_args()
    x = Row(args.word, right=args.tail)
    t, n = args.time, args.distance
    initial = board(x, args.site, t, n)
    pin, contact, launch, clock = replay(initial, t, n, flip=args.flip)
    print("physical input", pin, "at", base(t, n)+34, t)
    print("contact", hex(contact), "launch", hex(launch))
    print("prior highs", len(clock.highs))
    print("first 0010", clock.horizontal, "first 00100", clock.vertical)


if __name__ == "__main__":
    main()
