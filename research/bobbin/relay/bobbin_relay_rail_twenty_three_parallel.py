"""Replay the period-reduced prefix of the three-input Rule 30 array.

At the synchronized date the relevant part of the moving frame equals
its values on tick 0 or 2, depending on the common clock. Lean proves
this reduction. This module samples the small dates on the actual
initial row and never attempts the enormous full waiting interval.
"""
from argparse import ArgumentParser

from research.bobbin.relay.bobbin_relay_rail_twenty_three_watch import (
    TILE, WEST, cycle,
)
from research.bobbin.relay.bobbin_relay_rail_twenty_three_reset import patch, WIDTH
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

WORDS = TILE + (
    0xD37A61D49EAA7557AC74C2987CA9946D5EFCAF4AC3E9FD9D64AC8CD19CD59B9D79DC579F9BBF34581681636AA1563,
    0xD37A61D49EAA7557AC74C2987CA94E3579DBEAAF2038FD4DED089E30513C30A7870851C3105C523E3BE4476AA1563,
)


def stamp(k: int, n: int) -> int:
    """Proved synchronization tick for all tiles through index n."""
    if min(k, n) < 0:
        raise ValueError("negative delay or tile")
    h = 11*(28*k+34*n+54)
    return 46*((1+22*(1 << h))//23)


def install(k: int, selector: int, a: str, b: str) -> Row:
    if selector not in (0, 1) or len(binary(a)) != len(binary(b)):
        raise ValueError("expected a binary selector and equal-length inputs")
    east = patch(k, "", selector*WIDTH)
    west = "".join(f"{WORDS[2*int(x)+int(y)]:0372b}"
                   for x, y in zip(reversed(a), reversed(b), strict=True))
    return Row(west+east.data, -len(west), WEST, east.right)


def search() -> dict[int, tuple[int, int]]:
    """First (delay, offset) producing each three-input truth table."""
    phases = [list(cycle(word, 372)) for word in WORDS]
    result = {}
    for tick in range(14):
        words = [q[tick+2*s] for s in (0, 1) for q in phases]
        for site in range(372):
            code = sum(((word >> site) & 1) << j for j, word in enumerate(words))
            result.setdefault(code, (tick, site))
    return result


def read(k: int, s: int, a: str, b: str, *, backend="auto", diagnostic=None):
    """Sample T through T+17 using the proved phase reduction.

    An optional (tile, delay, offset) flips exactly that site in a
    diagnostic copy. No computed outputs are written back to the row.
    """
    if not a:
        raise ValueError("no tiles")
    row = install(k, s, a, b)
    count = len(a)
    changes = None
    if diagnostic is not None:
        i, delay, offset = diagnostic
        if not (0 <= i < count and 0 <= delay < 17 and 0 <= offset < 372):
            raise ValueError("diagnostic outside observation interval")
        t = 2*s+delay
        changes = (t, t-372*i-1-offset)
    windows = [(t, t-372*count, 372*count) for t in range(2*s, 2*s+18)]
    engine, rows = sample(row, windows, backend, flip=changes)
    return engine, [int(word, 2) for word in rows]


def bit(rows: list[int], tile: int, tick: int, offset: int) -> int:
    return rows[tick] >> (372*tile+offset) & 1


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", nargs="?", default="0011")
    parser.add_argument("b", nargs="?", default="0101")
    parser.add_argument("--delay", type=int, default=0)
    args = parser.parse_args()
    if not args.a:
        parser.error("provide at least one tile")
    t = stamp(args.delay, len(args.a)-1)
    print(f"{len(search())} tables. Phase-reduced replay, T has {t.bit_length()} bits.")
    for s in (0, 1):
        engine, rows = read(args.delay, s, args.a, args.b)
        print(f"{engine}, common input {s}, sampling ticks {2*s}..{2*s+17}")
        print("tile a b   sum carry   unequal NAND")
        for i, (a, b) in enumerate(zip(args.a, args.b, strict=True)):
            values = [bit(rows, i, tick, offset)
                      for tick, offset in ((15, 47), (15, 46), (16, 47), (17, 48))]
            print(f"{i:4} {a} {b}   {values[0]}   {values[1]}       {values[2]}     {values[3]}")


if __name__ == "__main__":
    main()
