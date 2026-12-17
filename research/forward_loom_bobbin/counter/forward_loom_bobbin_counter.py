"""Independent two-bit increments on the original Bobbin source.

Input pairs have the most significant bit first. The low bit reaches
the head first. Every read below is an actual head at a phase-2 pop.
An optional diagnostic replaces just the two indicated head bits for
one sweep and stops after reading the two new heads.
"""

from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE, X, Y
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import W, sweep
from research.general.rule30.rule30 import binary

LOW = 277, 308, 290, 252
HIGH = 8377, 8378, 8340, 8327
WIDTH = 12765


def frame(pair):
    """Fixed positions, with each bit controlling its own disjoint banks."""
    a, b = binary(pair)
    blank = "00000"
    return ((Y if b == "1" else blank) + W[0] +
            (X if a == "0" else blank) + (X if b == "1" else blank)*509 +
            W[3] + W[2] + W[1] +
            (Y if a == "1" else blank) + (Y if b == "0" else blank)*510)


def seed(bits):
    z = binary(bits)
    if len(z) % 2:
        raise ValueError("expected pairs of bits")
    return "".join(frame(z[i:i+2]) for i in range(0, len(z), 2)) + W[0]+W[3]+W[2]


class Reading(NamedTuple):
    tick: int
    stage: int
    pairs: str


def follow(q, t, n, stage, replace=None):
    """Consume one whole generation, recording pairs in high-low order."""
    if replace is not None:
        cell, pair = replace
        if not 0 <= cell < n or len(binary(pair)) != 2:
            raise ValueError("expected a cell index and two replacement bits")
    result = [None]*(2*n)
    start = t
    for i in range(len(q)):
        bit = q.popleft()
        j, k = divmod(i, WIDTH)
        if j < n and k in (LOW[stage], HIGH[stage]):
            lane = int(k == LOW[stage])
            if replace is not None and j == cell:
                bit = pair[lane]
            if t % 5 != 2:
                raise AssertionError("unexpected operand phase")
            result[2*j+lane] = bit
        if bit == "1":
            q.extend(TABLE[t % 5])
        t += 1
    return t, Reading(start, stage, "".join(result))


def rows(bits, sweeps=5):
    z = binary(bits)
    if sweeps < 0:
        raise ValueError("expected a nonnegative sweep count")
    q = deque(seed(z))
    t = sweep(q, 0)
    for k in range(sweeps):
        t, reading = follow(q, t, len(z)//2, (k+1) % 4)
        yield reading


def trial(bits, k, cell, pair):
    """Replace one pair in generated sweep k. Re-read only this cell.

    Changing the number of emitted bits can also displace later cells.
    The original clock is valid up to this next reading.
    """
    z = binary(bits)
    if k < 0:
        raise ValueError("expected a nonnegative sweep index")
    q = deque(seed(z))
    t = sweep(q, 0)
    for _ in range(k):
        t = sweep(q, t)
    t, _ = follow(q, t, len(z)//2, (k+1) % 4, (cell, pair))
    _, after = follow(q, t, cell+1, (k+2) % 4)
    return after.pairs[2*cell:2*cell+2]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="00011011")
    parser.add_argument("--sweeps", type=int, default=5)
    parser.add_argument("--replace", nargs=3, metavar=("SWEEP", "CELL", "PAIR"))
    args = parser.parse_args()
    if args.replace is None:
        for entry in rows(args.bits, args.sweeps):
            print(entry)
    else:
        k, cell, pair = args.replace
        print(trial(args.bits, int(k), int(cell), pair))
