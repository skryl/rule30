"""A sixteen-tick conditional write, read and second write in Rule 30."""

from argparse import ArgumentParser
from typing import NamedTuple


# The index f describes the side input z as a unary function of x.
# Each pair stores the two writer headers for old high bit c = 0 and 1.
WORDS = (
    (129644, 130246), (130044, 126050), (7624, 129254), (98668, 129442)
)
TICKS, WIDTH = 16, 24
TILE = 0x36c09f5d261e145fb23
PATCH = 0x3f7f859fdcef02f6d56e36c09f5d261e145fb23


def advance(row, ticks):
    """Run Rule 30 on rays j = physical site - tick, low site first."""
    for _ in range(ticks):
        row ^= (row >> 1) | (row >> 2)
    return row


class Record(NamedTuple):
    f: int
    c: int
    d: int
    e: int

    def writer(self):
        return WORDS[self.f][self.c] | self.d

    def reader(self):
        return 34 | self.e

    def triple(self, x):
        return self.d ^ (1-x), self.c ^ x, (self.f >> x) & 1

    def result(self, x):
        a, b, z = self.triple(x)
        return self.e ^ (a if b else z)


IDLE = Record(1, 0, 0, 1)


def extend(head, ticks, tail, count):
    """Fill count sites below head with the unique prescribed image."""
    a = b = 0
    row = head
    for i in range(ticks):
        a |= (row & 1) << i
        b |= ((row >> 1) & 1) << i
        row = advance(row, 1)
    bits = bytearray()
    for i in reversed(range(count)):
        flips = a | b
        bit = ((tail >> i) ^ flips.bit_count()) & 1
        bits.append(48+bit)
        col = (flips << 1) | bit
        for shift in (1, 2, 4, 8):
            col ^= col << shift
        a, b = col & ((1 << ticks)-1), a
    return (head << count) | (int(bits, 2) if count else 0)


def prefix(records):
    """Pack sites -24*n to -1. This makes no use of gate values."""
    row = count = 0
    for record in reversed(records):
        row = extend(record.reader(), 5, row, count)
        row = extend(record.writer(), 11, row, count+6)
        count += WIDTH
    return row


def prepare(records, count, initial=1):
    """A finite segment of the exact infinite row and the index of ray 0."""
    if count < 0 or initial not in (0, 1):
        raise ValueError("expected nonnegative count and binary input")
    if any(r.f not in range(4) or any(v not in (0, 1) for v in r[1:]) for r in records):
        raise ValueError("expected a unary code in 0..3 and three bits")
    data = list(records) + [IDLE]*max(0, count-len(records))
    origin = WIDTH*len(data)
    return prefix(data) | (initial << origin), origin


class Event(NamedTuple):
    stage: int
    tick: int
    site: int
    x: int
    d: int
    c: int
    a: int
    b: int
    z: int
    e: int
    second: int
    kept: int
    result: int


def replay(records, count, initial=1, replace=None, post=None):
    """Check an ordinary orbit or one intervention.

    replace=(k,a,b,z) sets the three cells at tick 16*k+11.
    post=(k,u) sets just the rewritten low cell at tick 16*k+12.
    """
    if replace is not None and post is not None:
        raise ValueError("choose a single change")
    for option, size in ((replace, 4), (post, 2)):
        if option is not None and (len(option) != size or option[0] not in range(count)
                                   or any(v not in (0, 1) for v in option[1:])):
            raise ValueError("expected a stage in range and binary replacements")
    row, j = prepare(records, count, initial)
    x = initial
    for k in range(count):
        r = records[k] if k < len(records) else IDLE
        assert (row >> j) & 1 == x
        j -= 18
        assert (row >> j) & 0x3ffff == r.writer()
        row = advance(row, 11)
        a, b, z = r.triple(x)
        assert (row >> j) & 7 == a+2*b+4*z
        assert (row >> (j-6)) & 63 == r.reader()
        if replace is not None and replace[0] == k:
            _, a, b, z = replace
            row = (row & ~(7 << j)) | ((a+2*b+4*z) << j)
        row = advance(row, 1)
        second = (row >> j) & 1
        assert second == a ^ (b | z)
        kept = second
        if post is not None and post[0] == k:
            if not (a or b or z):
                raise ValueError("the post-write guarantee excludes triple 000")
            kept = post[1]
            row ^= (second ^ kept) << j
        row = advance(row, 4)
        j -= 6
        result = (row >> j) & 1
        assert result == r.e ^ (a if b else z) ^ second ^ kept
        yield Event(k, TICKS*k, -8*k, x, r.d, r.c, a, b, z, r.e, second, kept, result)
        x = result


def check():
    """Enumerate every continuation in the two local certificates."""
    for f in range(4):
        for c in range(2):
            for d in range(2):
                r = Record(f, c, d, 0)
                u = r.writer()
                assert u & 3 == d+2*c
                for v in range(128):
                    a, b, z = r.triple(v & 1)
                    for m in range(4):
                        q = advance((v << 18) | (u ^ m), 11)
                        assert q & 7 == (a+2*b+4*z) ^ m
                for lo in range(16):
                    low = (u << 4) | lo
                    assert len({advance((v << 22) | low, 11) & 15 for v in range(16)}) == 1
    for e in range(2):
        for v in range(32):
            a, b, z = v & 1, (v >> 1) & 1, (v >> 2) & 1
            assert advance((v << 6) | 34 | e, 5) & 1 == e ^ (a if b else z)
        for lo in range(16):
            low = ((34 | e) << 4) | lo
            assert len({advance((v << 10) | low, 5) & 15 for v in range(16)}) == 1


def parse(word):
    if len(word) != 4 or word[0] not in "0123" or any(v not in "01" for v in word[1:]):
        raise ValueError("records use digits fcde, for example 3101")
    return Record(*map(int, word))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("records", nargs="*", help="four digits fcde per record")
    parser.add_argument("--count", type=int, default=8)
    parser.add_argument("--initial", type=int, choices=(0, 1), default=1)
    parser.add_argument("--replace", nargs=4, type=int, metavar=("STAGE", "A", "B", "Z"))
    parser.add_argument("--post", nargs=2, type=int, metavar=("STAGE", "BIT"))
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
    try:
        data = [parse(w) for w in args.records]
        events = list(replay(data, args.count, args.initial, args.replace, args.post))
    except ValueError as error:
        parser.error(str(error))
    print("stage  tick   site  x  d  c  A  B  Z  e  second  kept  result")
    for event in events:
        print("{:5} {:5} {:6} {:2} {:2} {:2} {:2} {:2} {:2} {:2} {:7} {:5} {:7}".format(*event))
