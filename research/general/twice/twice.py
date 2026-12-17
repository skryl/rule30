"""Two decrements on one row of Rule 30, with optional tests at write dates."""

from argparse import ArgumentParser
from typing import NamedTuple

WIDTH = 404
TICKS = 264
HEAD = 0x2000404452949652
PACKET = 0xd9652d965259496525949652d9652d9652594b65949652594b65949652d96525949652594b659496525949652d96525949652


def advance(row, ticks):
    """Bit j is on the space-time ray whose position at time t is j+t."""
    for _ in range(ticks):
        row ^= (row >> 1) | (row >> 2)
    return row


def bit(row, i):
    return row >> i & 1


def write(row, i, v):
    return row ^ ((bit(row, i) ^ v) << i)


def addr(i):
    """Ray of digit i, counting from the least significant digit."""
    return 24 if i == 0 else -281 - WIDTH * (i - 1)


def start(i):
    return TICKS * max(0, i - 1)


def encode(word):
    """Pack a binary numeral and return the array index of ray zero."""
    if not word or any(ch not in '01' for ch in word):
        raise ValueError("expected a nonempty word over 0,1")
    row = HEAD | (int(word[-1]) << 24)
    for b in reversed(word[:-1]):
        row = row << WIDTH | PACKET | (int(b) << 123)
    return row, WIDTH * (len(word) - 1)


class Event(NamedTuple):
    digit: int
    ray: int
    first_tick: int
    second_tick: int
    old: int
    first_borrow: int
    second_borrow: int
    first: int
    second: int


def replay(word, *, low=None, changes=None):
    """Run the dense schedule and report raw digits in increasing order.

    low is an optional replacement for digit 0 at tick 1. changes maps
    other digit numbers to replacements at their first result times.
    Higher edits are supported here on the delayed branch.
    """
    row, origin = encode(word)
    bits = [int(b) for b in reversed(word)]
    row = advance(row, 1)
    assert bit(row, origin + 24) == 1 - bits[0]
    if low is not None:
        if low not in (0, 1):
            raise ValueError("expected a binary value for the first low write")
        bits[0] = 1 - low
        row = write(row, origin + 24, low)
    if changes:
        if bits[0] != 1:
            raise ValueError("higher edits need the delayed branch")
        for i, v in changes.items():
            if i not in range(1, len(bits)) or v not in (0, 1):
                raise ValueError("expected an existing high digit and a bit")
    dates = {0: [0]}
    for i in range(1, len(bits)):
        dates.setdefault(start(i), []).append(i)
    now = 1
    result = []
    x, y = 1, 1
    for t, group in dates.items():
        old = advance(row, t + 196 - now)
        before = advance(old, 7)
        a = advance(before, 1)
        for i in group:
            if changes and i in changes:
                a = write(a, origin + addr(i), changes[i])
        pre = advance(a, 11)
        b = advance(pre, 1)
        for i in group:
            j = origin + addr(i)
            if i > 0:
                assert (bit(before, j + 2), bit(before, j + 10)) == (x, y)
            digit = bits[i]
            assert bit(old, j) == digit
            assert bit(before, j) == 1 - (digit ^ x)
            if changes and i in changes:
                digit = changes[i]
            u, v = bit(a, j), bit(b, j)
            assert u == digit ^ x
            assert v == u ^ y
            assert bit(pre, j) == 1 - v
            result.append(Event(i, addr(i), t + 204, t + 216, bit(old, j), x, y, u, v))
            x, y = x & u, y & v
        row, now = b, t + 216
    return result


def words(events):
    return tuple("".join(str(getattr(e, field)) for e in reversed(events))
                 for field in ("old", "first", "second"))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="binary numeral, most significant digit first")
    parser.add_argument("--low", type=int, choices=(0, 1), help="replace the new low bit at tick 1")
    parser.add_argument("--write", metavar=("DIGIT", "VALUE"), type=int, nargs=2,
                        action="append", help="replace a first high write, counting from digit 0")
    args = parser.parse_args()
    try:
        events = replay(args.word, low=args.low, changes=dict(args.write or ()))
    except ValueError as exc:
        parser.error(str(exc))
    print("digit    ray    tick U    tick V   old    c1    c2    U    V")
    for e in events:
        print(f"{e.digit:5} {e.ray:6} {e.first_tick:9} {e.second_tick:9}"
              f" {e.old:5} {e.first_borrow:5} {e.second_borrow:5} {e.first:4} {e.second:4}")
    print("   ".join(words(events)))
