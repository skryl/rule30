"""Equal-length pilot inputs defeating any fixed periodic moving detector."""

from __future__ import annotations

import argparse
from dataclasses import dataclass

from research.compass_queue.overview import compass_queue as queue
from research.compass.ring import compass_ring as ring
from research.compass.tally.compass_tally import Board
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Example:
    quiet: str
    marked: str
    delay: int


def board():
    return Board(0, queue.header(ring.PILOT))


def parameters(layout):
    if layout == "queue":
        return 512, 128, board().P, queue.body
    if layout == "ring":
        return 4096, 416, 32, ring.body
    raise ValueError("choose queue or ring")


def witness(layout: str, period: int) -> Example:
    """Find the first repeated residue of the block difference.

    Reducing the ordinary-tick difference directly can shorten the pair
    relative to the proof's bound of three times the clock period.
    """
    if period < 1:
        raise ValueError("expected a positive clock period")
    stride, bump, tick, value = parameters(layout)
    seen = {0: 0}
    gap = 0
    for s in range(1, period+1):
        gap = (gap*stride+tick*bump) % period
        if gap in seen:
            r = seen[gap]
            a = "000"*s
            b = "000"*r+"001"*(s-r)
            delay = tick*(value(b)-value(a))
            if delay <= 0 or delay % period:
                raise AssertionError("wrong displacement")
            return Example(a, b, delay)
        seen[gap] = s
    raise AssertionError("missing repeated residue")


def queue_strip(bits, ticks, backend, size=1 << 20):
    """Advance a closed suffix with zero right tail, in bounded chunks."""
    used = None
    while ticks:
        n = min(ticks, size)
        used, (bits,) = sample(Row(bits), [(n, n, len(bits))], backend)
        ticks -= n
    return used, bits

def replay(layout: str, backend="auto"):
    """Replay the three-bit pair. Longer examples are proved symbolically."""
    if not EXE.is_file() or backend == "python":
        raise RuntimeError("build orbit_fast for the large physical replay")
    a = witness(layout, 1)
    if layout == "queue":
        # 256 rays below the origin and the whole header. No discarded
        # ray can influence a retained cell. At the right the tail is zero.
        q = board()
        cells = "0"*256+q.header

        def launch(word):
            return queue_strip(cells, q.P*queue.launch(0, word)+1, backend)[1]

        used, shifted = queue_strip(launch(a.quiet), a.delay, backend)
        if shifted != launch(a.marked):
            raise AssertionError("queue suffix differs")
        return used, a.delay, len(shifted)
    # Ring uses the full installed rows. Cover the entire support, one
    # period of the right tail, and the area newly reached from the left.
    quiet = ring.encode(a.quiet, backend)
    marked = ring.encode(a.marked, backend)
    if quiet.start - 2*a.delay != marked.start:
        raise AssertionError("wrong left boundary")
    lo = marked.start
    width = len(marked.data)+143
    used, (shifted,) = sample(quiet, [(a.delay, lo+a.delay, width)], backend)
    if shifted != cone(marked, lo, lo+width):
        raise AssertionError("ring rows differ")
    return used, a.delay, width

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("layout", choices=("queue", "ring"))
    parser.add_argument("--period", type=int, default=1)
    parser.add_argument("--replay", action="store_true", help="replay the 000 / 001 pair")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(witness(args.layout, args.period))
    if args.replay:
        mode, t, n = replay(args.layout, args.backend)
        print(mode, "000 reaches the moving row of 001 after", t, "ticks.",
              n, "cells matched.")
