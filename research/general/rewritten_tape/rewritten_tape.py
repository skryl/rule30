"""Follow both writes to each destination and the ensuing NAND handoff."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.packets.relay import evolve, packed
from research.general.routed_tape.routed_tape import DOCK, PERIOD, _background, ground, pair
from research.general.rule30.rule30 import Row
from research.general.target_switch.target_switch import packet

COMMAND = {
    (0, 0): 0x1198BA494F7D246E44617CAEE88,
    (1, 0): 0x1198BA494F7D24682949AB8896E,
    (0, 1): 0x1249EE38EF125EE9B8EF590305C,
    (1, 1): 0x1249EE38EF125EEF43F7444FE8F,
}
WIDTH, TICKS = 105, 70


def encode(v, targets):
    """Preloads that realize a given sequence of first writes."""
    for a, d in targets:
        yield a, d ^ v
        v = 1 ^ ((a ^ d) & d)


@lru_cache(maxsize=64)
def prefix(pairs, size):
    """Construct the left field by inverting the commands, last to first."""
    count = size-WIDTH*len(pairs)
    if count < 0:
        raise ValueError("too few cells for this tape")
    word = int(ground(count)[::-1] or "0", 2)
    mask = (1 << (2*TICKS))-1
    for p in reversed(pairs):
        target, word = word, COMMAND[p]
        for j in reversed(range(count)):
            cell = (evolve((word & mask) << 1, TICKS) ^ (target >> j)) & 1
            word = (word << 1) | cell
        count += WIDTH
    return format(word, f"0{size}b")[::-1] if size else ""


def seed(v, pairs):
    """Return the full seed, including the fixed tails."""
    pairs = tuple(pairs)
    size = 206+PERIOD*len(pairs)
    _, ring = _background()
    offset = (size-DOCK) % PERIOD
    left = ring[offset:]+ring[:offset]
    return Row(prefix(pairs, size) + packet(0, v), -size, left, "0")


def window(v, pairs, extra=0):
    """The part of the seed required for one pass and extra cells on the left."""
    if extra < 0:
        raise ValueError("negative number of extra cells")
    pairs = tuple(pairs)
    size = WIDTH*len(pairs)+extra
    return Row(prefix(pairs, size) + packet(0, v), -size)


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
    first: str
    second: str
    output: str


def _round(state, k, offset, flags):
    """Advance the packed row continuously, with optional diagnostic flips."""
    data = _word(state, offset)
    seen = []
    for j, flag in zip((4, 2, 0), flags):
        state = evolve(state, 1)
        seen.append((state >> (offset+j)) & 1)
        state ^= int(flag) << (offset+j)
    dest = offset-59
    state = evolve(state, 24)
    preload = _word(state, dest)
    writes = []
    for i in (3, 5):
        state = evolve(state, 8)
        state ^= int(flags[i]) << dest
        state ^= int(flags[i+1]) << (dest+4)
        writes.append(_word(state, dest))
    state = evolve(state, 27)
    e = Event(TICKS*k, (TICKS-WIDTH)*k, data, *seen, preload, *writes,
              _word(state, offset-WIDTH))
    return state, e


def replay(v, pairs, flips=None):
    """The ordinary orbit has all flags zero. No stage is reinitialized."""
    pairs = tuple(pairs)
    edits = flips or {}
    for k, bits in edits.items():
        if not 0 <= k < len(pairs) or len(bits) != 7 or set(bits)-set("01"):
            raise ValueError("give seven flip bits for an existing round")
    row = window(v, pairs)
    state = packed(row.data)
    for k in range(len(pairs)):
        state, e = _round(state, k, -row.start-WIDTH*k, edits.get(k, "0000000"))
        yield e


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("v", type=int, choices=(0, 1), help="initial sender")
    parser.add_argument("pairs", nargs="+", type=pair, help="preload pairs")
    parser.add_argument("--first", action="store_true", help="specify first writes instead")
    parser.add_argument("--at", type=int, default=0, help="zero-based diagnostic round")
    parser.add_argument("--flips", default="0000000",
                        help="flip bits at +1, +2, +3, +35 low/high, +43 low/high")
    args = parser.parse_args()
    loads = encode(args.v, args.pairs) if args.first else args.pairs
    print(" tick  site  input   +1 +2 +3    +27      +35      +43      +70")
    try:
        for e in replay(args.v, loads, {args.at: args.flips}):
            print(f"{e.tick:5} {e.site:5}  {e.data}   {e.sent}  {e.received}  {e.read}"
                  f"    {e.preload}   {e.first}   {e.second}   {e.output}")
    except ValueError as exc:
        parser.error(str(exc))
