"""Stationary detector replay for the two-bit live feedback register."""
import argparse
from functools import lru_cache
from typing import NamedTuple

from recurrent_program import CLOCK, _ground
from rule30 import Row
from two_feedback import MASK
from two_feedback_full import _prepend
from two_feedback_parity import DETECTOR
from two_feedback_quad import LEVELS, letters


def _clear(tape, n, d):
    t, offset = 546*n, 6*(42*n+d)
    if offset < t:
        return False
    z = int(tape[offset-t:offset+64+t], 2)
    for j in range(t, -1, -1):
        if (z >> j) & ((1 << 64)-1) == 0xaaaaaaaaaaaaaaaa:
            return False
        z ^= (z >> 1) | (z >> 2)
    return True


def _build(qs, d, check):
    total = d+42*len(qs)
    stripe = "10"*(36*total)
    ground = _ground(19*total)
    tail, clocks = "", 0
    cmds = [CLOCK]*d
    for q in reversed(qs):
        cmds.extend([CLOCK]*41 + [q])
    for k, q in enumerate(cmds, 1):
        tail, clocks = _prepend(q, tail, clocks, ground, stripe, k)
        if check and k > d and (k-d) % 42 == 0:
            if not _clear(tail + stripe[len(tail):], (k-d)//42, d):
                return None
    return (tail + stripe[len(tail):])[::-1]


@lru_cache(maxsize=16)
def _tape(qs):
    n = len(qs)
    compact = _build(qs, 10+56*n, True)
    return compact if compact is not None else _build(qs, 10+85720*n, False)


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
