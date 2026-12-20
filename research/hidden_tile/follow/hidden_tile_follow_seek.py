"""One-site probes and the first matching address on a Rule 30 storage field."""

from argparse import ArgumentParser
from functools import cache

from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow.hidden_tile_follow_countdown import ALARM, west
from research.hidden_tile.follow.hidden_tile_follow_phase import SPAN, layers

WIDTH = 31671
PIN = 8929
BASE = 161


@cache
def cell(b):
    if b not in (0, 1):
        raise ValueError("expected a binary cell")
    word = [0]*17+[1, 0, 1, 1, 1, 1]+[b, 1-b, 0]+[0, 0, 0, 0, 1, 0, 1, 1]
    plates = [f"{layers(c)[(4+13*i)%34]:0{SPAN[c]}b}"[::-1] for i, c in enumerate(word)]
    return "".join(reversed(plates))


def stock(data):
    return Row("".join(cell(int(b)) for b in binary(data)), BASE, west(), cell(0))


def clear(row, mask):
    """Set every addressed pin to zero. No stored value is inspected."""
    if row.start != BASE or len(binary(mask))*WIDTH != len(row.data):
        raise ValueError("one mask bit per stored bit")
    s = bytearray(row.data, "ascii")
    for k, b in enumerate(mask):
        if b == "1":
            s[WIDTH*k+PIN] = ord("0")
    return Row(s.decode("ascii"), row.start, row.left, row.right)


def install(data, mask):
    return clear(stock(data), mask)


def replay(data, mask, *, backend="auto", follow=0):
    """Search every tick to a length-only bound. Never alter the orbit."""
    if follow < 0:
        raise ValueError("negative follow count")
    x = install(data, mask)
    through = 514+2388*(11+39*max(0, len(data)-1))
    engine, t = first(x, ALARM, through, backend)
    result = ""
    if follow and t is not None:
        _, bits = sample(x, [(t+1776*n, -612*n, 1) for n in range(1, follow+1)], engine)
        result = "".join(bits)
    return engine, t, result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", help="stored bits, address 0 first")
    parser.add_argument("mask", help="one clear request per address")
    parser.add_argument("--follow", type=int, default=0)
    args = parser.parse_args()
    name, tick, raw = replay(args.data, args.mask, follow=args.follow)
    print(name, "first hit", tick)
    if raw:
        print("moving register", raw)
