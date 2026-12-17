"""Repeated nonlinear updates of stored Rule 30 bits on one fixed orbit."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.switch_chain.switch_chain import PATCH, TILE, advance


def seed(depth):
    """Reference prefix from ray -depth up through 0, low site first."""
    row = 1
    for d in range(1, depth+1):
        if d <= 155:
            bit = (PATCH >> (155-d)) & 1
        else:
            bit = (TILE >> ((155-d) % 76)) & 1
        row = (row << 1) | bit
    return row


def start(i):
    return (4**i-1)//3


class Event(NamedTuple):
    stage: int
    tick: int
    target_ray: int
    x: int
    b: int
    z: int
    alpha: int
    beta: int
    gamma: int
    result: int


class Orbit:
    """The 256-tick chain begins at the switch's second low write.
    The 16-tick chain uses the same row, starting at tick zero.
    """
    def __init__(self, count, linked=True):
        if count < 1:
            raise ValueError("at least one gate required")
        self.count = count
        self.stride, self.offset = (256, 12) if linked else (16, 0)
        self.period = 2**(2*count+1)
        depth = max(40, 8*count)
        while True:
            first = advance(seed(depth), self.offset)
            row = first
            taps = []
            for i in range(2*count+1):
                row = advance(row, self.stride*(1 << max(0, i-1)))
                if row == first:
                    break
                taps.append(depth+1-(row ^ first).bit_length())
            else:
                break
            depth *= 2
        assert all(a < b for a, b in zip(taps, taps[1:]))
        self.taps = taps
        self.depth = taps[-1]
        self.rows = []
        row = first >> (depth-self.depth)
        for _ in range(self.period):
            self.rows.append(row)
            row = advance(row, self.stride)
        assert row == self.rows[0]

    def digit(self, m, j):
        return (self.rows[m % self.period] >> (self.depth-self.taps[j])) & 1

    def data(self, m, i):
        return tuple(self.digit(m+start(i), 2*i+j) for j in range(3))

    def mask(self, m, i):
        # Four observations determine the fixed polarity of this gate.
        step = 4**i
        m %= step
        table = {}
        for k in range(4):
            j = m+step*k
            x, b, z = self.data(j, i)
            result = self.digit(j+start(i+1), 2*i+2)
            table[x, b] = result ^ z
        a = table[0, 0] ^ table[0, 1]
        b = table[0, 0] ^ table[1, 0]
        c = table[0, 0] ^ (a & b)
        assert all(table[x, y] == (c ^ ((x ^ a) & (y ^ b))) for x, y in table)
        return a, b, c

    def record(self, m, i, raw=False):
        _, b, z = self.data(m, i)
        if raw:
            return b, z
        alpha, beta, gamma = self.mask(m, i)
        y = b ^ beta
        return y, z ^ gamma ^ (alpha & y)

    def dial(self, x, records, raw=False):
        """Choose a launch one low phase bit at a time."""
        if len(records) != self.count or x not in (0, 1):
            raise ValueError("bad program length or initial bit")
        m = x ^ self.digit(0, 0)
        for i, pair in enumerate(records):
            if len(pair) != 2 or any(v not in (0, 1) for v in pair):
                raise ValueError("expected binary pairs")
            for j in range(2):
                if self.record(m, i, raw)[j] != pair[j]:
                    m += 1 << (2*i+j+1)
        assert m < self.period
        return m

    def replay(self, m):
        """Check all samples on a single evolving row."""
        row = self.rows[m % self.period]
        for i in range(self.count):
            x, b, z = self.data(m, i)
            alpha, beta, gamma = self.mask(m, i)
            a, j, k = (self.depth-self.taps[2*i+l] for l in range(3))
            assert ((row >> a) & 1, (row >> j) & 1, (row >> k) & 1) == (x, b, z)
            row = advance(row, self.stride*4**i)
            result = (row >> k) & 1
            assert result == z ^ gamma ^ ((x ^ alpha) & (b ^ beta))
            y, target = self.record(m, i)
            assert result == target ^ (x & y)
            assert row == self.rows[(m+start(i+1)) % self.period]
            yield Event(i, self.offset+self.stride*(m+start(i)),
                        -self.taps[2*i+2], x, b, z, alpha, beta, gamma, result)

    def triggers(self, n):
        if n >= len(self.taps) or n < 0:
            raise ValueError("tap outside this prefix")
        bits = []
        for m in range(2**n):
            key = sum(self.digit(m, i) << i for i in range(n))
            bits.append((key, self.digit(m, n) ^ self.digit(m+1, n)))
        assert sorted(k for k, _ in bits) == list(range(2**n))
        assert sum(v for _, v in bits) % 2 == 1
        return [v for _, v in sorted(bits)]


def feedback(count=8):
    """The real right prefix; consecutive rows here are 256 ticks apart."""
    row = seed(24)
    for k in range(count):
        before = advance(row, 11)
        second = advance(before, 1)
        later = advance(second, 4)
        a, b, c = ((second >> i) & 1 for i in (6, 4, 3))
        d = (row >> 6) & 1
        assert a == 1-d
        if k % 8 < 2:
            assert before & 63 == 34 | (1-((k//8) & 1))
            assert later & 1 == (before & 1) ^ d
        yield k, 256*k, d, a, b, c, before & 1, later & 1
        row = advance(row, 256)
        more = advance(row, 12)
        assert tuple((more >> i) & 1 for i in (6, 4, 3)) == (
            1-a, b ^ (1-a), c ^ ((1-a) & b))


def parse(word):
    if not word or len(word) % 2 or any(c not in "01" for c in word):
        raise ValueError("expected a nonempty string of binary pairs")
    return [(int(a), int(b)) for a, b in zip(word[::2], word[1::2])]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pairs", nargs="?", default="110110")
    parser.add_argument("--initial", type=int, choices=(0, 1), default=1)
    parser.add_argument("--raw", action="store_true", help="prescribe physical second and target bits")
    parser.add_argument("--short", action="store_true", help="use stride 16 at tick 0")
    parser.add_argument("--feedback", action="store_true", help="show the same returning rays")
    parser.add_argument("--launch", type=int, help="observe this launch instead of looking one up")
    args = parser.parse_args()
    if args.feedback:
        print("visit  start   d  A  B  C   ray -24 at +11 and +16")
        for item in feedback(16):
            print("{:5} {:6} {:3} {:2} {:2} {:2} {:9} {:9}".format(*item))
        raise SystemExit
    try:
        data = parse(args.pairs)
        orbit = Orbit(len(data), linked=not args.short)
        launch = args.launch
        if launch is None:
            launch = orbit.dial(args.initial, data, args.raw)
        if launch < 0:
            raise ValueError("nonnegative launch required")
    except ValueError as error:
        parser.error(str(error))
    print("rays", [-d for d in orbit.taps])
    print("launch", launch, "stride", orbit.stride)
    print("gate  start tick   target   x  b  z   alpha beta gamma  output")
    for event in orbit.replay(launch):
        print("{:4} {:11} {:8} {:3} {:2} {:2} {:7} {:4} {:5} {:7}".format(*event))
