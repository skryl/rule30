"""Follow a five-tick sender, its receiving register and subsequent gates."""

import argparse
from functools import lru_cache
from itertools import islice

from research.general.bank.recurrent_bank import BLOCK
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row

LOADER = 0x990278DA9
DATA = 0x117666


def _field():
    """Left cells at delivery. Shift 52 rays left every 36 ticks."""
    window = BLOCK
    for j in reversed(range(52)):
        yield (window >> j) & 1
    while True:
        cell = (evolve(window << 1, 36) ^ (window >> 51)) & 1
        yield cell
        window = ((window << 1) | cell) & ((1 << 72)-1)


def background():
    """Invert the 31-tick loader. Yield initial cells from -1 leftwards."""
    window = LOADER
    for j in reversed(range(36)):
        yield (window >> j) & 1
    for target in _field():
        cell = (evolve(window << 1, 31) ^ target) & 1
        yield cell
        window = ((window << 1) | cell) & ((1 << 62)-1)


@lru_cache(maxsize=16)
def _prefix(rounds):
    return ''.join(map(str, islice(background(), 36+52*rounds)))[::-1]


def seed(u, x, rounds):
    """Finite restriction containing every cell used by this replay."""
    if u not in (0, 1) or x not in (0, 1) or rounds < 1:
        raise ValueError("supply two bits and a positive number of rounds")
    data = DATA | u | (x << 8)
    return Row(_prefix(rounds) + format(data, "021b")[::-1], -36-52*rounds)


def replay(u, x, rounds, flips="000"):
    """Yield (tick, physical site, value) just before any diagnostic flip."""
    row = seed(u, x, rounds)
    if len(flips) != 3 or set(flips)-set("01"):
        raise ValueError("expected three flip bits")
    state, tick, offset = packed(row.data), 0, -row.start
    for t, y, flag in zip((5, 8, 11), (8, 4, 0), flips):
        state = evolve(state, t-tick)
        tick = t
        yield t, t+y, (state >> (offset+y)) & 1
        state ^= int(flag) << (offset+y)
    for k in range(rounds):
        t, y = 31+36*k, -32-52*k
        state = evolve(state, t-tick)
        yield t, t+y, (state >> (offset+y)) & 1
        state = evolve(state, 4)
        yield t+4, t+y-2, (state >> (offset+y-6)) & 1
        tick = t+4


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ux", choices=("00", "01", "10", "11"))
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--flips", default="000", help="flip at ticks 5, 8 or 11")
    args = parser.parse_args()
    print(" tick   site   bit")
    try:
        for t, site, bit in replay(*map(int, args.ux), args.rounds, args.flips):
            print(f"{t:5} {site:6} {bit:5}")
    except ValueError as exc:
        parser.error(str(exc))
