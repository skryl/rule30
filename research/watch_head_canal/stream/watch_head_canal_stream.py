"""Independent raw Queue ages and first-packet timings.

The moving reader uses the shape (1, 3). The detector sees the same
installation and remains the pair 01 at every tick.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import Program
from research.watch_head_canal.overview.watch_head_canal import HEAD

PROGRAM = Program(("1", "101"))


@dataclass(frozen=True)
class Visit:
    index: int
    phase: int
    tape: str
    tick: int
    writes: str
    marked: bool


def visits(steps):
    if HEAD != int(("1"+"".join(PROGRAM.rules)+"1")[::-1], 2):
        raise AssertionError("raw header")
    age = launch(0, "1")
    last = None
    for i, (p, w) in enumerate(PROGRAM.states("1", steps)):
        if not w or "00" in w or w.endswith("0"):
            raise AssertionError("unproductive tape")
        tick = 4*(launch(3*i, w)-age)
        if last is not None and tick <= last:
            raise AssertionError("nonpositive duration")
        yield Visit(i, p, w, tick, PROGRAM.rules[p] if w[0] == "1" else "",
                    p == 1 and w[0] == "1")
        last = tick


def separation(tick):
    """Smallest station count whose first alarm is strictly later."""
    return max(0, (tick-1142)//129+1)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("steps", type=int, nargs="?", default=6)
    args = parser.parse_args()
    records = list(visits(args.steps))
    for record in records:
        print(record)
    n = separation(records[-1].tick)
    print("station count", n, "first 01", 1142+129*n)
