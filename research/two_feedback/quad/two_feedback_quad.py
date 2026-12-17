"""Physical replay of the 546-tick DECJZ / refill-to-three loop."""
import argparse
from functools import lru_cache
from typing import NamedTuple

from research.general.recurrent.recurrent import LEFT, _evolve
from research.general.recurrent_program.recurrent_program import CODE, CLOCK, _ground, _prepend
from research.two_feedback.overview.two_feedback import MASK, PACKETS
from research.general.rule30.rule30 import Row


LEVELS = (PACKETS[0], 0xfbadfc004ef988f2d24cdcee6,
          PACKETS[1], 0xa5a8c2404ef988f2d24cdcee6)
BOTH = 107309


def letters(x, h):
    if min(x, h) < 0:
        raise ValueError("negative counter")
    return ((BOTH,)*min(x, h) + (CLOCK,)*max(x-h, 0) +
            (CODE["00"],)*max(h-x, 0) + (CODE["10"],))


@lru_cache(maxsize=16)
def _tape(qs):
    tail = ""
    for q in reversed(qs):
        for _ in range(41):
            tail = _prepend(CLOCK, tail)
        tail = _prepend(q, tail)
    n = 272 + max(0, (len(tail)-272+12237)//12238)*12238
    return (tail + _ground(n)[len(tail):])[::-1]


def seed(x, h, high=0):
    """Physical X=x, Y=h+2*high."""
    if high not in (0, 1):
        raise ValueError("high must be a bit")
    tape = _tape(letters(x, h))
    return Row(tape + f"{LEVELS[2*high]:0102b}"[::-1], -len(tape), LEFT)


class Visit(NamedTuple):
    index: int
    x_positive: int
    h_zero: int
    level: int
    flag: int | None
    residual: int | None
    next_low: int | None


def replay(row, count, edit=None):
    """Run one cone through count returns with an optional raw gate edit."""
    if count < 0 or (edit is not None and not 0 <= edit < count):
        raise ValueError("invalid pass count or edit")
    lo, hi = -11-798*count, 101+294*count
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    for n in range(count+1):
        j = -798*n-lo
        level = LEVELS.index((z >> j) & MASK)
        x_positive, h_zero = (z >> (j-11)) & 1, (z >> (j-1)) & 1
        raw = ((z >> (j+42)) & 1) + 2*(1-((z >> (j+78)) & 1))
        if raw != level:
            raise AssertionError("bad live register")
        if not x_positive or n == count:
            yield Visit(n, x_positive, h_zero, level, None, None, None)
            break
        z = _evolve(z, 201)
        k = j-201-20
        flag, residual, low = (z >> k) & 1, (z >> (k+7)) & 1, (z >> (k-3)) & 1
        if n == edit:
            z ^= 1 << k
        yield Visit(n, x_positive, h_zero, level, flag, residual, low)
        z = _evolve(z, 345)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("h", type=int)
    parser.add_argument("--high", type=int, choices=(0, 1), default=0)
    parser.add_argument("--edit", type=int)
    args = parser.parse_args()
    for v in replay(seed(args.x, args.h, args.high), args.x, args.edit):
        print(v)
