"""Stationary halting detector for the one-bit Y feedback variant."""
import argparse
from functools import lru_cache
from typing import NamedTuple

from recurrent import _evolve
from recurrent_program import _ground
from rule30 import Row
from two_feedback import PACKETS, MASK


DETECTOR = 0x1c94c45ffcb049e330aaaaaaaaaaaaaaaaa


@lru_cache(maxsize=16)
def _tape(x):
    """Pull the alternating left wall through 44*x identical commands."""
    turns = 44*x
    stripe = "10" * (36*turns)
    ground = _ground(19*turns)
    tail = ""
    for k in range(1, turns+1):
        # The first 19*k cells are the known clock, for every continuation.
        j = 19*k
        state = int(ground[max(0, j-26):j], 2)
        out = []
        last = j
        for i in range(j, 72*k):
            target = tail[i-j] if i-j < len(tail) else stripe[i-19]
            bit = int(target) ^ (_evolve(state << 1, 13) & 1)
            state = ((state << 1) | bit) & ((1 << 26)-1)
            out.append(str(bit))
            if out[-1] != stripe[i]:
                last = i+1
            if i-j >= len(tail) and i+1 >= last+26:
                break
        tail = "".join(out[:last-j])
    return (ground + tail + stripe[len(ground)+len(tail):])[::-1]


def seed(x, b):
    if x < 0 or b not in (0, 1):
        raise ValueError("X must be nonnegative and Y a bit")
    return Row(_tape(x) + f"{PACKETS[b]:0102b}"[::-1], -2904*x, "10")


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
