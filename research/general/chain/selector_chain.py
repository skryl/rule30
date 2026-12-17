"""Compile and replay a chain of data-dependent Rule 30 encounters."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from itertools import islice

from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row

SCAN = 0x1DDDDDDDDDDDDDDDDD9D
LINK = 0x3C988B6B69
LOADER = 0x25E76C50EC50EC50EC50EC03
START = 0x86F9825E76C50EC50EC50EC50EC03


def _prepend(target, width, command, ticks):
    """Recover earlier cells from right to left by the XOR boundary rule."""
    mask = (1 << (2*ticks)) - 1
    word = command
    for i in reversed(range(width)):
        first = (target >> i) ^ evolve((word & mask) << 1, ticks)
        word = (word << 1) | (first & 1)
    return word


@lru_cache(maxsize=16)
def _prefix(n):
    """The entire program depends only on the number of links."""
    code = 0
    for k in range(n+1):
        code = _prepend(code, 118*k, LINK, 26)
        code = _prepend(code, 118*k+40, SCAN, 52)
    width = 118*n+40
    return _prepend(code & ((1 << width)-1), width, LOADER, 11)


def seed(u, v, links):
    """Put raw operands at sites 17 and 18. All other cells are fixed."""
    if u not in (0, 1) or v not in (0, 1) or links < 0:
        raise ValueError("two binary inputs and a nonnegative link count required")
    width = 118*(links+1)
    right = (START >> 95) | u | (v << 1)
    x = _prefix(links) | (right << (width+17))
    return Row(format(x, f"0{width+38}b")[::-1], -width)


def background():
    """Generate the common left tail in order from site -119 outwards.

    Our 178-bit window determines one earlier bit. The finite-state
    recurrence proves eventual periodicity, even without its period.
    """
    x = packed(seed(0, 0, 0).data)
    mask = (1 << 178)-1
    while True:
        bit = (evolve(x >> 117, 11) ^ evolve(x << 1, 89)) & 1
        yield bit
        x = ((x << 1) | bit) & mask


def prefix(u, v, links):
    """Restrict the single infinite orbit's input to the part needed here."""
    if links < 0:
        raise ValueError("nonnegative link count required")
    head = seed(u, v, 0)
    cells = "".join(map(str, islice(background(), 118*links)))[::-1]
    return Row(cells+head.data, head.start-len(cells))


@dataclass(frozen=True)
class Encounter:
    stage: int
    selector: int
    writes: tuple[int, ...]
    read: int
    command: int
    tick: int
    site: int
    result: int
    after_flip: int | None


def replay(u, v, links, diagnostics=False, finite=False):
    """Follow one row and measure the first detector change in each scan.

    Diagnostics use separate copies. Each copy changes only the selected
    result cell and measures the next scheduled result 78 ticks later.
    """
    row = (seed if finite else prefix)(u, v, links)
    x = evolve(packed(row.data), 11)
    for k in range(links+1):
        start = 11+78*k
        j = -78-118*k
        shift = j-row.start
        selector = (x >> (shift+78)) & 1
        writes = []
        snapshot = x
        for age in range(0, 65, 16):
            word = (snapshot >> shift) & 2047
            after = evolve(snapshot, 4)
            result = (after >> shift) & 1
            if (word >> 6) & 1:
                tick = start+age+4
                diagnostic = None
                if diagnostics and k < links:
                    other = evolve(after ^ (1 << shift), 78)
                    diagnostic = (other >> (shift-118)) & 1
                yield Encounter(k, selector, tuple(writes), tick-4, word & 1,
                                tick, j+tick, result, diagnostic)
                break
            writes.append(result)
            snapshot = evolve(after, 12)
        else:
            raise AssertionError(f"no receiver at stage {k}")
        x = evolve(x, 78)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("uv", help="two raw bits, in increasing site order")
    parser.add_argument("--links", type=int, default=3, help="n links give n+1 encounters")
    parser.add_argument("--diagnostics", action="store_true", help="test each link in an edited copy")
    parser.add_argument("--seed", action="store_true", help="print the initial row")
    parser.add_argument("--finite", action="store_true", help="compile a finite chain independently")
    args = parser.parse_args()
    if len(args.uv) != 2 or set(args.uv)-{"0", "1"} or args.links < 0:
        parser.error("supply two bits and a nonnegative number of links")
    u, v = map(int, args.uv)
    if args.seed:
        row = (seed if args.finite else prefix)(u, v, args.links)
        print(f"start {row.start}, cells {row.data}")
    print("stage  select  writes  read  mode  output  site  bit" +
          ("  next after flip" if args.diagnostics else ""))
    for r in replay(u, v, args.links, args.diagnostics, args.finite):
        writes = "".join(map(str, r.writes))
        line = (f"{r.stage:5}  {r.selector:6}  {writes:>6}  {r.read:4}  {r.command:4}"
                f"  {r.tick:6}  {r.site:4}  {r.result:3}")
        if r.after_flip is not None:
            line += f"  {r.after_flip:15}"
        print(line)
