"""Replay two depth-indexed sets of movies on the prescribed walk."""

import argparse
from dataclasses import dataclass

from research.compass_queue.overview import compass_queue as queue
from research.compass.ring import compass_ring as ring
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row


@dataclass(frozen=True)
class Test:
    origin: int
    clock: int
    rows: int
    hit: str
    quiet: str


QUEUE = Test(3, 4, 9, "0", "1")
RING = Test(0, 13, 6, "10", "1")


def times(k):
    return range((1 << (k+1)) if k else 0, 1 << (k+2))


def movies(row: Row, test, k, width, backend="auto"):
    """Absolute sites are held fixed over each movie of consecutive rows."""
    slots = times(k)
    n = test.rows
    windows = [(t, test.origin-k+t-(n-1), width+n-1)
               for t in range(slots.start, slots.stop+n-1)]
    used, strips = sample(row, windows, backend)
    return used, [(t % test.clock,
                   tuple(strips[i+j][n-1-j:n-1-j+width] for j in range(n)))
                  for i, t in enumerate(slots)]


def compare(test, left, right, width, depth, backend="auto"):
    if width < 1 or depth < 0:
        raise ValueError("need a nonempty movie and a nonnegative depth")
    first = None
    counts = []
    for k in range(depth+1):
        name, lo = movies(left, test, k, width, backend)
        other, hi = movies(right, test, k, width, backend)
        if name != other or set(lo) != set(hi):
            raise AssertionError(("movie sets differ", k))
        if first is None and lo != hi:
            first = next(t for t, a, b in zip(times(k), lo, hi, strict=True) if a != b)
        counts.append(len(set(lo)))
    return name, first, tuple(counts)


def check_source():
    # A single 0 is removed. A single 1 reproduces itself.
    if tuple(Program(("1",)).states(QUEUE.hit, 1)) != ((0, "0"), (0, "")):
        raise AssertionError("missing Queue stop")
    if tuple(Program(("1",)).states(QUEUE.quiet, 1)) != ((0, "1"), (0, "1")):
        raise AssertionError("missing Queue loop")
    if list(ring.PILOT.states(RING.hit, 2))[-1] != (2, "10"):
        raise AssertionError("missing Ring mark")
    states = list(ring.PILOT.states(RING.quiet, 6))
    if states[0] != states[-1] or any(i == 2 and w.startswith("1") for i, w in states):
        raise AssertionError("missing Ring cycle")


def replay(test, width=6, depth=12, backend="auto"):
    check_source()
    if test == QUEUE:
        left, right = (queue.encode(Program(("1",)), w, backend)
                       for w in (test.hit, test.quiet))
    elif test == RING:
        left, right = (ring.encode(w, backend) for w in (test.hit, test.quiet))
    else:
        raise ValueError("unknown layout")
    return compare(test, left, right, width, depth, backend)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--depth", type=int, default=12)
    parser.add_argument("--width", type=int, default=6)
    args = parser.parse_args()
    for name, test in (("Queue", QUEUE), ("Ring", RING)):
        used, first, counts = replay(test, args.width, args.depth, args.backend)
        print(name, used, "first difference in order", first)
        print("matching set sizes", *counts)
