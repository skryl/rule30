"""Four successive decrements on one set of raw Rule 30 digits."""

from argparse import ArgumentParser
from typing import NamedTuple

TICKS = 324
WIDTH = 500
HEAD = 0x3eac2000404452949652
TIMER = 0xd9652d9652594965259496525949652594b65949652d9652d9652594b6594b6594b65949652d9652594965259496525949652d96525949652
PACKET = 0xd9652d96525949652594965259496525949652d9652d9652d96525949652594b65949652d9652d9652594b65949652594b659496525949652d96525949652
DATES = (552, 558, 570, 582, 594)


def advance(row, ticks):
    for _ in range(ticks):
        row ^= (row >> 1) | (row >> 2)
    return row


def bit(row, i):
    return row >> i & 1


def write(row, i, v):
    return row ^ ((bit(row, i) ^ v) << i)


def ray(i):
    """Digit numbering starts at the least significant digit."""
    return (24, -125)[i] if i < 2 else -829 - WIDTH * (i - 2)


def phase(i):
    return TICKS * max(i - 2, 0)


def encode(word):
    """Return the packed row and the index of physical site zero."""
    if len(word) < 2 or any(x not in "01" for x in word):
        raise ValueError("expected a binary numeral of at least two digits")
    row = HEAD | (int(word[-1]) << 24)
    row = row << 452 | TIMER | (int(word[-2]) << 327)
    for b in reversed(word[:-2]):
        row = row << WIDTH | PACKET | (int(b) << 123)
    return row, 452 + WIDTH * (len(word) - 2)


class Trace(NamedTuple):
    low_cycle: tuple
    words: tuple
    low_write: int
    next_write: int


def replay(word, *, low=None, second=None, high=None):
    """Run without edits, or replace individual physical writes.

    low is the literal assigned at tick 1. It holds the complement of
    the incoming low digit. second is the literal assigned at 108.
    high=(i,b) targets digit i at its read date 552+phase(i).
    """
    row, origin = encode(word)
    n = len(word)
    if any(v is not None and v not in (0, 1) for v in (low, second)):
        raise ValueError("expected binary assignments")
    if high is not None and (len(high) != 2 or high[0] not in range(2, n)
                             or high[1] not in (0, 1)):
        raise ValueError("expected an existing higher digit and a binary assignment")
    x, y = origin + 24, origin - 125
    row = advance(row, 1)
    if low is not None:
        row = write(row, x, low)
    first = bit(row, x)
    row = advance(row, 99)
    result = []
    for t in range(5):
        if t:
            row = advance(row, 8)
        if t == 1:
            if second is not None:
                row = write(row, y, second)
            other = bit(row, y)
        result.append(str(bit(row, y)) + str(bit(row, x)))
    out = [[] for _ in DATES]
    now = 132
    for k in range(max(1, n - 2)):
        digits = range(min(3, n)) if not k else (k+2,)
        for j, date in enumerate(DATES):
            t = k*TICKS + date
            row = advance(row, t - now)
            now = t
            if j == 0 and high is not None and k == high[0] - 2:
                row = write(row, origin + ray(k+2), high[1])
            for i in digits:
                out[j].append(str(bit(row, origin + ray(i))))
    return Trace(tuple(result), tuple("".join(reversed(x)) for x in out), first, other)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="binary numeral, most significant digit first")
    parser.add_argument("--low", type=int, choices=(0, 1), help="replace the tick 1 write")
    parser.add_argument("--second", type=int, choices=(0, 1), help="replace the tick 108 write")
    parser.add_argument("--high", nargs=2, type=int, metavar=("DIGIT", "BIT"),
                        help="replace a high write, starting at digit 2")
    args = parser.parse_args()
    try:
        trace = replay(args.word, low=args.low, second=args.second, high=args.high)
    except ValueError as exc:
        parser.error(str(exc))
    print("Low digits at ticks 100, 108, 116, 124 and 132")
    print("   ".join(trace.low_cycle))
    print("All digits in numerical order, using the staggered read dates")
    print("   ".join(trace.words))
    print("digit    ray   first read      read 0     1     2     3     4")
    for i, _ in enumerate(args.word):
        samples = [w[-1-i] for w in trace.words]
        print(f"{i:5} {ray(i):6} {phase(i)+552:12} {samples[0]:>11}    "
              + "     ".join(samples[1:]))
