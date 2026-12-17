"""Stationary detector replay for the two-bit live feedback register."""
import argparse
from functools import lru_cache
from typing import NamedTuple

from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback import MASK
from research.two_feedback.overview.two_feedback_compile import compact, fast
from research.two_feedback.parity.two_feedback_parity import DETECTOR
from research.two_feedback.quad.two_feedback_quad import LEVELS, letters


@lru_cache(maxsize=16)
def _tape(qs):
    n = len(qs)
    tape = compact(qs, 10+56*n, 42)
    return tape if tape is not None else fast(qs, 10+85720*n, 42)


def seed(x, h, high=0):
    if high not in (0, 1):
        raise ValueError("high must be a bit")
    tape = _tape(letters(x, h))
    return Row(tape + f"{LEVELS[2*high]:0102b}"[::-1], -66*(len(tape)//72), "10")


class Trace(NamedTuple):
    register: tuple[int, ...]
    flags: tuple[int, ...]
    hits: tuple[int, ...]


def replay(row, edit=None):
    """Simulate the full cone through the stationary pinning bound."""
    k, rem = divmod(len(row.data)-102, 72)
    if rem or k < 42 or row.start != -66*k or row.left != "10" or row.right != "0":
        raise ValueError("invalid board geometry")
    horizon = 13*k+27
    lo, hi = -64-horizon, 101+horizon
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    active = True
    levels, flags, hits = [], [], []
    for t in range(horizon+1):
        n, dt = divmod(t, 546)
        j = 6*k-252*n-lo-t
        if active and dt == 0:
            levels.append(LEVELS.index((z >> j) & MASK))
            active = (z >> (j-11)) & 1
        if active and dt == 201:
            flags.append((z >> (j-20)) & 1)
            if n == edit:
                z ^= 1 << (j-20)
        if (z >> (-64-lo-t)) & ((1 << 137)-1) == DETECTOR:
            hits.append(t)
        z ^= (z >> 1) | (z >> 2)
    if edit is not None and not 0 <= edit < len(flags):
        raise ValueError("edit must select an active pass")
    return Trace(tuple(levels), tuple(flags), tuple(hits))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("h", type=int)
    parser.add_argument("--high", type=int, choices=(0, 1), default=0)
    parser.add_argument("--edit", type=int)
    args = parser.parse_args()
    print(replay(seed(args.x, args.h, args.high), args.edit))
