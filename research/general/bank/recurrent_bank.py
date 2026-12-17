"""Replay paired writes and later reads on one Rule 30 orbit."""

import argparse
from dataclasses import dataclass
from functools import lru_cache
from itertools import islice
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row

BLOCK = 0x771BB07D48CA3
LEFT = 0x6AF9FA5353872
WORD = 0x1166


def _check(u, v, rounds):
    if u not in (0, 1) or v not in (0, 1) or rounds < 1:
        raise ValueError("two bits and a positive number of rounds required")


def background():
    """Yield the fixed negative cells in order from -1 to the left."""
    for i in reversed(range(52)):
        yield (LEFT >> i) & 1
    window = LEFT | (WORD << 52)
    while True:
        cell = (evolve(window << 1, 36) ^ (window >> 51)) & 1
        yield cell
        window = ((window << 1) | cell) & ((1 << 72)-1)


@lru_cache(maxsize=16)
def _left(rounds):
    return "".join(map(str, islice(background(), 52*rounds)))[::-1]


def seed(u, v, rounds):
    """Restrict the infinite row to the part used by this display."""
    _check(u, v, rounds)
    right = WORD | u | (v << 4)
    return Row(_left(rounds)+format(right, "013b")[::-1], -52*rounds)


def compiled(rounds):
    """Independently obtain the negative cells by inverting each block."""
    if rounds < 1:
        raise ValueError("positive number of rounds required")
    code = 0
    mask = (1 << 72)-1
    for k in range(rounds+1):
        x = BLOCK
        for i in reversed(range(52*k)):
            cell = (evolve((x & mask) << 1, 36) ^ (code >> i)) & 1
            x = (x << 1) | cell
        code = x
    y = evolve(code, 4) >> 46
    return format(y & ((1 << (52*rounds))-1), f"0{52*rounds}b")[::-1]


def pair(x, offset):
    return ((x >> offset) & 1, (x >> (offset+4)) & 1)


def put(x, offset, uv):
    u, v = uv
    _check(u, v, 1)
    return (x & ~(17 << offset)) | ((u+16*v) << offset)


@dataclass(frozen=True)
class Event:
    tick: int
    site: int
    available: bool
    initial: tuple[int, int]
    second: tuple[int, int]
    marker: tuple[int, int]
    command: str


def replay(u, v, rounds, visit=0, first=None, second=None):
    """Track two physical cells, with optional edits at one bank visit."""
    row = seed(u, v, rounds)
    x = packed(row.data)
    available = True
    count = 0
    for k in range(rounds):
        j = -52*k-row.start
        select = available and count == visit
        if select and first is not None:
            x = put(x, j, first)
        one = evolve(x, 1)
        command = format((one >> j) & 2047, "011b")[::-1]
        five = evolve(one, 4)
        if select and second is not None:
            five = put(five, j, second)
        gate = evolve(five, 27)
        output = pair(gate, j-46)
        yield Event(36*k, -16*k, available, pair(x, j), pair(five, j),
                    output, command)
        count += int(available)
        available = bool(output[0])
        x = evolve(gate, 4)
    if (first is not None or second is not None) and count <= visit:
        raise ValueError("visit outside the display, use more rounds")


def compact(words, rounds):
    """Place finite bank windows side by side without the sparse clock."""
    if not words:
        raise ValueError("missing input words")
    rows = [seed(u, v, rounds).data for u, v in words]
    return Row("".join(rows), -52*rounds)


def _bits(s):
    if len(s) != 2 or set(s)-set("01"):
        raise argparse.ArgumentTypeError("expected a pair such as 10")
    return tuple(map(int, s))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("uv", type=_bits, help="two initial cells in physical order")
    ap.add_argument("--rounds", type=int, default=7)
    ap.add_argument("--visit", type=int, default=0, help="zero-based visit for diagnostics")
    ap.add_argument("--first", type=_bits, help="replace an entire first write")
    ap.add_argument("--second", type=_bits, help="replace both cells five ticks later")
    ap.add_argument("--seed", action="store_true", help="show finite restriction")
    args = ap.parse_args()
    if args.rounds < 1 or args.visit < 0:
        ap.error("positive rounds and nonnegative visit required")
    if args.seed:
        row = seed(*args.uv, args.rounds)
        print(f"start {row.start}, cells {row.data}")
    print(" tick  site   visit  pair   tick+1       +5   +32")
    visit = 0
    try:
        for ev in replay(*args.uv, args.rounds, args.visit, args.first, args.second):
            label = str(visit) if ev.available else "-"
            visit += int(ev.available)
            start, second, mark = ("".join(map(str, bits))
                                   for bits in (ev.initial, ev.second, ev.marker))
            print(f"{ev.tick:5} {ev.site:5} {label:>7}    {start}   "
                  f"{ev.command}  {second}    {mark}")
    except ValueError as exc:
        ap.error(str(exc))
