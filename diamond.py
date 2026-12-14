"""Scan pairs of raw Rule 30 bits or subtract one from a binary word."""

from argparse import ArgumentParser
from typing import NamedTuple

WIDTH, TICKS = 436, 288
PACKET = 0x594b6594b6594b65949652594b6594b65949652d96525949652d9652d9652d96525949652594b65949652594b6594b659496525949652
HEAD = 0x994b659496525949652
IDLE = (0, 1)


def state(c):
    return HEAD | (c << 73)


def packet(a, b):
    return PACKET | (a << 347) | (b << 435)


def encode(pairs, initial=1):
    """Each argument bit occupies one site. Return the row and index of ray 0."""
    if initial not in (0, 1):
        raise ValueError("expected a binary controller")
    row = state(initial)
    n = 0
    for a, b in pairs:
        if a not in (0, 1) or b not in (0, 1):
            raise ValueError("expected two raw bits")
        row = (row << WIDTH) | packet(a, b)
        n += WIDTH
    return row, n


def advance(row, ticks):
    for _ in range(ticks):
        row ^= (row >> 1) | (row >> 2)
    return row


def cell(row, i):
    return (row >> i) & 1


def set_cell(row, i, value):
    return row ^ ((cell(row, i) ^ value) << i)


class Event(NamedTuple):
    stage: int
    tick: int
    controller: int
    a: int
    b: int
    old_low: int
    old_high: int
    low: int
    high: int
    target: int
    returned: int
    result: int


def replay(pairs, initial=1, *, replace=None, post=None):
    """Check the entire remaining tape after every instruction.

    replace=(k,u,v) sets the first writes after 48 ticks.
    post=(k,z) sets only the low return at 110 ticks.
    """
    items = list(pairs)
    row, j = encode(items, initial)
    for option, size in ((replace, 3), (post, 2)):
        if option is None:
            continue
        if (len(option) != size or option[0] not in range(len(items))
                or any(x not in (0, 1) for x in option[1:])):
            raise ValueError("expected a stage index and binary values")
    c = initial
    for k, (a, b) in enumerate(items):
        i, h = j-89, j-1
        rest = (1 << (j-WIDTH))-1
        unused = row & rest
        assert row >> j & ((1 << 76)-1) == state(c)
        assert (cell(row, i), cell(row, h)) == (a, b)
        row = advance(row, 47)
        old_low, old_high = cell(row, i), cell(row, h)
        assert (old_low, old_high) == (1-a, 1-b)
        assert (cell(row, j), cell(row, j+1)) == (c, 0)
        row = advance(row, 1)
        assert (cell(row, i), cell(row, h)) == (a, old_high ^ c)
        if replace and replace[0] == k:
            row = set_cell(set_cell(row, i, replace[1]), h, replace[2])
        u, v = cell(row, i), cell(row, h)
        row = advance(row, 61)
        w = cell(row, i)
        assert w == u ^ (c & (1-v))
        row = advance(row, 1)
        assert cell(row, i) == 1-w
        if post and post[0] == k:
            row = set_cell(row, i, post[1])
        z = cell(row, i)
        row = advance(row, 178)
        j -= WIDTH
        result = cell(row, j+73)
        assert result == ((1-u) & z if c else u)
        assert row >> j & ((1 << 76)-1) == state(result)
        assert row & rest == unused
        yield Event(k, TICKS*k, c, a, b, old_low, old_high, u, v, w, z, result)
        c = result


def parse(word):
    if not word or any(c not in '01' for c in word):
        raise ValueError("expected a nonempty binary word")
    return [(0, 1-int(c)) for c in reversed(word)]


def subtract(word, initial=1):
    """Read a conventional most-significant-bit-first input."""
    events = list(replay(parse(word), initial))
    result = ''.join(str(e.high) for e in reversed(events))
    borrow = events[-1].result
    assert int(result, 2)+initial == int(word, 2)+(borrow << len(word))
    return result, borrow


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pairs", nargs="*", help="raw low and high input bits, e.g. 01 11 10")
    parser.add_argument("--word", help="subtract the incoming bit from this binary word")
    parser.add_argument("--initial", type=int, choices=(0, 1), default=1)
    parser.add_argument("--replace", type=int, nargs=3, metavar=("K", "U", "V"))
    parser.add_argument("--post", type=int, nargs=2, metavar=("K", "Z"))
    parser.add_argument("--extra", type=int, default=0, help="show more idle instructions")
    args = parser.parse_args()
    if args.extra < 0 or (args.word is not None and args.pairs):
        parser.error("use --word or raw pairs with a nonnegative --extra")
    try:
        if args.word is None:
            pairs = [(int(a), int(b)) for a, b in args.pairs] or [IDLE]*4
        else:
            pairs = parse(args.word)
        events = list(replay(pairs+[IDLE]*args.extra, args.initial,
                             replace=args.replace, post=args.post))
    except ValueError as error:
        parser.error(str(error))
    print("step  tick  C  a  b  old pair  writes  W  Z  next")
    for e in events:
        print("{:4} {:5} {:2} {:2} {:2} {:5}{} {:6}{} {:2} {:2} {:5}".format(*e))
    if args.word is not None:
        out = ''.join(str(e.high) for e in reversed(events[:len(pairs)]))
        print("high outputs", out, "final controller", events[len(pairs)-1].result)
        if not (args.replace or args.post):
            assert (out, events[len(pairs)-1].result) == subtract(args.word, args.initial)


if __name__ == "__main__":
    main()
