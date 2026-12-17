"""Replay repeated handoffs into preloaded destinations in Rule 30."""

import argparse
from dataclasses import dataclass
from functools import lru_cache
from itertools import islice

from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row

BLOCK = 0x20F1296117C
WIDTH = 42
TICKS = 28


def background():
    """Read the fixed left background outwards from site -1."""
    window = BLOCK
    for j in reversed(range(WIDTH)):
        yield (window >> j) & 1
    while True:
        x = (evolve(window << 1, TICKS) ^ (window >> (WIDTH-1))) & 1
        yield x
        window = ((window << 1) | x) & ((1 << (2*TICKS))-1)


@lru_cache(maxsize=16)
def _prefix(rounds):
    return ''.join(map(str, islice(background(), WIDTH*rounds)))[::-1]


def packet(u, v):
    if u not in (0, 1) or v not in (0, 1):
        raise ValueError("expected two bits")
    return f"{u}111{v}1"


def seed(u, v, rounds):
    """Only the finite part of the fixed initial row used by this replay."""
    if rounds < 1:
        raise ValueError("positive number of rounds required")
    return Row(_prefix(rounds) + packet(u, v), -WIDTH*rounds)


def _word(state, offset):
    return format((state >> offset) & 63, "06b")[::-1]


@dataclass(frozen=True)
class Event:
    tick: int
    site: int
    data: str
    sent: int
    received: int
    read: int
    preload: str
    output: str


def replay(u, v, rounds, flips=None):
    """Allow flips at +1, +2 and +3 and an optional low flip at +28."""
    row = seed(u, v, rounds)
    yield from run(row, rounds, flips)


def run(row, rounds, flips=None):
    """Simulate the packed initial row without resetting any stage."""
    state = packed(row.data)
    edits = flips or {}
    for k, bits in edits.items():
        if not 0 <= k < rounds or len(bits) not in (3, 4) or set(bits)-set("01"):
            raise ValueError("give three or four flip bits for an existing round")
    for k in range(rounds):
        offset = -row.start-WIDTH*k
        data = _word(state, offset)
        seen = []
        for j, flag in zip((4, 2, 0), edits.get(k, "000")):
            state = evolve(state, 1)
            seen.append((state >> (offset+j)) & 1)
            state ^= int(flag) << (offset+j)
        dest = offset-WIDTH
        state = evolve(state, 2)
        preload = _word(state, dest)
        state = evolve(state, TICKS-5)
        bits = edits.get(k, "000")
        if len(bits) == 4:
            state ^= int(bits[3]) << dest
        yield Event(TICKS*k, (TICKS-WIDTH)*k, data, *seen, preload,
                    _word(state, dest))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("uv", choices=("00", "01", "10", "11"))
    parser.add_argument("--rounds", type=int, default=7)
    parser.add_argument("--at", type=int, default=0, help="zero-based diagnostic round")
    parser.add_argument("--flips", default="000", help="flip at +1, +2, +3 and optionally +28 ticks")
    args = parser.parse_args()
    print(" tick  site  input   +1 +2 +3   preload   output")
    try:
        for e in replay(*map(int, args.uv), args.rounds, {args.at: args.flips}):
            print(f"{e.tick:5} {e.site:5}  {e.data}   {e.sent}  {e.received}  {e.read}"
                  f"    {e.preload}   {e.output}")
    except ValueError as exc:
        parser.error(str(exc))
