"""Independent checks of lhallee's alternating right channel.

    python3 prize_channel.py
    python3 prize_channel.py --paths
    python3 prize_channel.py --wide

See PRIZE_CHANNEL.md for the reference, gap conventions and proof limits.
Only the Python standard library is needed. The finite model permits
independent exterior inputs on successive ticks.
"""

import argparse
from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re


def double_step(width: int, word: int, first: int, second: int) -> int:
    """Advance a right window across a white and a black center tick."""
    mask = (1 << width) - 1
    for boundary, exterior in ((0, first), (1, second)):
        row = (exterior << (width + 1)) | ((word & mask) << 1) | boundary
        word = (row ^ ((row >> 1) | (row >> 2))) & mask
    return word


@lru_cache(maxsize=131072)
def successors(width: int, x: int) -> frozenset[int]:
    return frozenset(double_step(width, x, a, b) for a, b in product(range(2), repeat=2))


def image(states, width=14):
    return {y for x in states for y in successors(width, x)}


@dataclass
class Limit:
    sizes: tuple[int, ...]
    ranks: bytes
    windows: set[int]


def limit14() -> Limit:
    """Take images until equality, retaining the final image index of each word."""
    states = set(range(1 << 14))
    ranks = bytearray(len(states))
    sizes = [len(states)]
    while (new := image(states)) != states:
        for x in new:
            ranks[x] += 1
        states = new
        sizes.append(len(states))
    return Limit(tuple(sizes), bytes(ranks), states)


def reference_ranks(source: str) -> bytes:
    """Read the five rank bitmaps from a local copy of ChannelLanguage.lean."""
    planes = []
    for i in range(5):
        match = re.search(rf"def rank14Bit{i} : Nat :=\s*(0x[0-9a-fA-F]+)", source)
        if match is None:
            raise ValueError(f"missing rank14Bit{i} bitmap")
        planes.append(int(match[1], 16))
    return bytes(sum(((p >> j) & 1) << i for i, p in enumerate(planes))
                 for j in range(1 << 14))


def follow(states, gaps: str, width: int = 14) -> set[int]:
    """Follow the given sequence of complete gaps starting at high samples."""
    states = {x for x in states if x & 1}
    for gap in gaps:
        d = int(gap)
        if d < 1:
            raise ValueError("gaps must be positive")
        for i in range(1, d+1):
            states = {y for x in states for y in successors(width, x)
                      if (y & 1) == (i == d)}
    return states


def future(states):
    """All forward descendants, including the starting states."""
    seen = set(states)
    frontier = seen
    while frontier:
        frontier = image(frontier) - seen
        seen.update(frontier)
    return seen


def can_stay(states):
    """Prune vertices with no continuing path in the specified subset."""
    while True:
        keep = {x for x in states if not successors(14, x).isdisjoint(states)}
        if keep == states:
            return keep
        states = keep


def pairs(states):
    """Gap pairs internal to a forward-closed set."""
    return {a+b for a, b in product("2345", repeat=2) if follow(states, a+b)}


def witness(start: int, end: int, gaps: str) -> dict:
    """Recover one explicit path, retaining a single history per endpoint."""
    if not start & 1:
        raise ValueError("the first sample must be high")
    paths = {start: ([start], [])}
    for gap in map(int, gaps):
        for i in range(1, gap+1):
            new = {}
            for x, (words, inputs) in paths.items():
                for a, b in product(range(2), repeat=2):
                    y = double_step(14, x, a, b)
                    if (y & 1) == (i == gap) and y not in new:
                        new[y] = words + [y], inputs + [[a, b]]
            paths = new
    if end not in paths:
        raise ValueError("no such gap path")
    states, inputs = paths[end]
    return {"states": states, "inputs": inputs, "gaps": list(map(int, gaps))}


def returns407() -> dict:
    """The short loop emits 35. Enter, n loops and exit emit 3 then n+2 fives."""
    return {
        "short": witness(407, 407, "35"),
        "enter": witness(407, 15975, "3"),
        "loop": witness(15975, 15975, "5"),
        "exit": witness(15975, 407, "55"),
    }


def wide_returns() -> tuple[int, int, list[int]]:
    """Detect the exact cycle of endpoint sets after a 3 and repeated fives.

    At width 30 search only the forward images of one particular base.
    A return witnesses membership in the limit set by repetition.
    """
    base = 149430679
    states = follow({base}, "3", 30)
    first = {}
    hits = []
    while (key := frozenset(states)) not in first:
        n = len(first)
        first[key] = n
        if base in states:
            hits.append(n)
        states = follow(states, "5", 30)
    return first[key], len(first) - first[key], hits


def example(blocks: int) -> str:
    """First blocks of a nonperiodic response compatible even with width 30.

    The parity of the number of set bits of the block index selects
    seven or nine fives. A block excludes its terminal high sample,
    which belongs to the following block.
    """
    return "".join("100" + "10000" * (7 + 2*(j.bit_count() % 2)) for j in range(blocks))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paths", action="store_true", help="emit the four width-14 paths as JSON")
    parser.add_argument("--wide", action="store_true", help="also check the width-30 returns")
    parser.add_argument("--lean", type=Path, help="compare every rank with ChannelLanguage.lean")
    args = parser.parse_args()
    if args.paths:
        print(json.dumps(returns407()))
        return
    limit = limit14()
    print("Image sizes", *limit.sizes)
    print("Rank SHA-256", sha256(limit.ranks).hexdigest())
    if args.lean:
        if reference_ranks(args.lean.read_text()) != limit.ranks:
            parser.error("rank tables disagree")
        print("All 16384 ranks agree")
    main_set = future({407})
    outside = can_stay(limit.windows - main_set)
    print("States reachable from 407", len(main_set))
    print("States with infinite paths outside", len(outside))
    print("Pairs in the limit set", *sorted(pairs(limit.windows)))
    print("Pairs from the 407 component", *sorted(pairs(main_set)))
    for trigger in ("33", "5555555", "53535", "333333335"):
        ends = follow(main_set, trigger)
        print(trigger, len(ends), "endpoints, reach all 407 descendants", future(ends) == main_set)
    for name, path in returns407().items():
        print(name, *path["states"])
    if args.wide:
        index, period, hits = wide_returns()
        print("Width 30, endpoint sets repeat from", index, "with period", period)
        print("Returns before first repeated set", *hits)


if __name__ == "__main__":
    main()
