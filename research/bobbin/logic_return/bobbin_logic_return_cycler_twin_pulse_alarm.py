"""Scan the ordinary Bobbin head stream with no phase or boundary trigger."""

from __future__ import annotations

import argparse
from dataclasses import dataclass

from .bobbin_logic_return_cycler_twin_pulse_reload import Pair, literal, stack
from .bobbin_logic_return_cycler_twin_pulse_scan import RULES

MARKER = "10000"*21 + "01000"*21
EXITS = ((4, "1"), (0, "0"*21 + "1"*21 + "3"))


@dataclass(frozen=True)
class Result:
    bits: int
    release: int
    commands: int
    earliest_end: int | None
    exhausted: bool


def run(pairs: list[Pair]) -> Result:
    word = literal(stack(pairs, EXITS))
    size = len(word)
    suffix = ""
    start = 0
    hit = None
    end_gate = 5 * len(pairs) + 5
    for step in range(end_gate + 7):
        if step == end_gate:
            release = start

        # This comparison covers all start positions, including a partial match
        # inside the previous sweep. No match affects the generated commands.
        check = suffix + word
        position = check.find(MARKER)
        if hit is None and position != -1:
            hit = start - len(suffix) + position + len(MARKER)
        suffix = check[-(len(MARKER)-1):]

        # A sweep consumes exactly 'word'. Only highs append to the next row.
        children = "".join(RULES[(start+i) % 5] for i, b in enumerate(word) if b == "1")
        start += len(word)
        word = children
    return Result(size, release, start, hit, not word)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("counts", nargs="+", type=int)
    args = p.parse_args()
    if len(args.counts) % 2:
        p.error("supply pairs of counts")
    print(run(list(zip(args.counts[::2], args.counts[1::2]))))
