"""Stationary halting detector for the one-bit Y feedback variant."""
import argparse
from typing import NamedTuple

from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback import PACKETS, MASK
from research.two_feedback.overview.two_feedback_compile import fast


DETECTOR = 0x1c94c45ffcb049e330aaaaaaaaaaaaaaaaa


def seed(x, b):
    if x < 0 or b not in (0, 1):
        raise ValueError("X must be nonnegative and Y a bit")
    return Row(fast((), 44*x) + f"{PACKETS[b]:0102b}"[::-1], -2904*x, "10")


class Trace(NamedTuple):
    register: tuple[int, ...]
    decisions: tuple[int, ...]
    hits: tuple[int, ...]


def replay(row, x, edit=None):
    """Observe the literal pattern at every tick through the pinning bound.

    X gives the launch geometry and horizon. Neither Y nor any predicted
    detector time or predicted output is used to simulate the cone.
    """
    if x < 0 or (edit is not None and not 0 <= edit < x):
        raise ValueError("need nonnegative X and an edit within the run")
    horizon = 572*x+27
    lo, hi = -64-horizon, 101+horizon
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    register, decisions, hits = [], [], []
    for t in range(horizon+1):
        n, dt = divmod(t, 572)
        j = 264*(x-n)-lo-t
        if dt == 0:
            register.append(PACKETS.index((z >> j) & MASK))
        if dt == 4:
            if n == edit:
                z ^= 1 << (j+72)
            decisions.append((z >> (j+72)) & 1)
        if (z >> (-64-lo-t)) & ((1 << 137)-1) == DETECTOR:
            hits.append(t)
        z ^= (z >> 1) | (z >> 2)
    return Trace(tuple(register), tuple(decisions), tuple(hits))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("b", choices=(0, 1), type=int)
    parser.add_argument("--edit", type=int, help="zero-based index of the flag to flip")
    args = parser.parse_args()
    print(replay(seed(args.x, args.b), args.x, args.edit))
