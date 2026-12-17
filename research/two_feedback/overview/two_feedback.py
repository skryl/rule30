"""Replay the two-counter DECJZ / INC loop from one physical Rule 30 row."""
import argparse
from functools import lru_cache
from typing import NamedTuple

from research.general.recurrent.recurrent import LEFT, _evolve
from research.general.recurrent_program.recurrent_program import CLOCK, CODE, _ground, _prepend
from research.general.rule30.rule30 import Row


PACKETS = (0xcf5035e0e7922ebad24cdcee6, 0x203fed020e7922ebad24cdcee6)
MASK = (1 << 102) - 1


@lru_cache(maxsize=32)
def _tape(x, h):
    """Zip unary X and high Y, followed by the common end symbol."""
    if min(x, h) < 0:
        raise ValueError("both unary amounts must be nonnegative")
    letters = ["01" if i < h else "10" for i in range(x)]
    letters += ["00"] * max(h-x, 0) + ["11"]
    tail = ""
    for q in reversed(letters):
        for _ in range(39):
            tail = _prepend(CLOCK, tail)
        tail = _prepend(CODE[q], tail)
    # Omit complete unused periods of the formal patch, preserving phase.
    size = 272 + max(0, (len(tail)-272+12237)//12238) * 12238
    return (tail + _ground(size)[len(tail):])[::-1]


def seed(x, h, b=0):
    """Physical input X=x, Y=h+b. Only the right packet depends on b."""
    if b not in (0, 1):
        raise ValueError("b must be a bit")
    tape = _tape(x, h)
    return Row(tape + f"{PACKETS[b]:0102b}"[::-1], -len(tape), LEFT)


class Visit(NamedTuple):
    index: int
    site: int
    tick: int
    x_positive: int
    h_zero: int
    low: int
    x_zero: int
    y_zero: int | None
    residual: int | None
    written: int | None


def replay(row, count, edit=None):
    """Run a single cone through count returns and read all launch packets.

    The optional intervention complements only the Y zero flag at one
    decision. No counter values or later packets are supplied to the run.
    """
    if count < 0 or (edit is not None and not 0 <= edit < count):
        raise ValueError("need nonnegative count and an edit within the run")
    lo, hi = -13-760*count, 101+280*count
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    for n in range(count+1):
        j = -760*n-lo
        b = PACKETS.index((z >> j) & MASK)
        p = ((z >> (j-1)) & 1, (z >> (j-13)) & 1, b,
             (_evolve(z, 1) >> (j-1)) & 1)
        if not p[0] or n == count:
            yield Visit(n, -240*n, 520*n, *p, None, None, None)
            break
        z = _evolve(z, 98)
        k = j-98+25
        zero = (z >> k) & 1
        residual = (z >> (k+8)) & 1
        if n == edit:
            z ^= 1 << k
        z = _evolve(z, 422)
        written = (z >> (j-760+82)) & 1
        yield Visit(n, -240*n, 520*n, *p, zero, residual, written)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("h", type=int)
    parser.add_argument("--low", choices=(0, 1), type=int, default=0)
    parser.add_argument("--edit", type=int, help="zero-based index of the flag to flip")
    args = parser.parse_args()
    for visit in replay(seed(args.x, args.h, args.low), args.x, args.edit):
        print(visit)
