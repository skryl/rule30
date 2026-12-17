"""Changing unary zero flags and nested Rule 30 counter writes on a single orbit."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head.contact.watch_head_contact import Source


def rank(b):
    return (b+1)*(2*b+3)


def invert(precision, residue):
    """Lift one bit at a time. Adding 2**i changes bit i and no earlier bit."""
    b = 0
    for i in range(precision):
        b |= (rank(b) ^ residue) & (1 << i)
    return b


def depth(b):
    """Index of the first zero digit of b."""
    n = b+1
    return (n & -n).bit_length()-1


def period(k):
    return 1 << max(1, k)


def evolve(x, t):
    """Bit zero is the left edge in a clipped, right-moving frame."""
    for _ in range(t):
        x ^= x >> 1 | x >> 2
    return x


@lru_cache(maxsize=2048)
def calibration(header, distance, t):
    return evolve(int(header[::-1], 2) << distance, t) & 1


@dataclass(frozen=True)
class Board:
    width: int
    data: str = ""

    def __post_init__(self):
        if self.width < 0:
            raise ValueError("negative board width")
        binary(self.data)

    @property
    def index(self):
        return 2*self.width+4

    @property
    def header(self):
        return "1"+self.data+"1"

    @property
    def P(self):
        return period(len(self.data)) << self.index

    @lru_cache(maxsize=256)
    def offsets(self, bits):
        if bits <= 0:
            raise ValueError("need a positive precision")
        source = Source(self.header, period(len(self.data)))
        return source.distances(self.index+bits)[self.index:]

    def distance(self, j=0):
        return self.offsets(j+1)[-1]

    def ray(self, j=0):
        return self.distance()-self.distance(j)

    def cap(self, j=0):
        return (self.distance(j)-3)//2

    def age(self, a):
        if not 0 <= a <= self.cap():
            raise ValueError("countdown outside the chosen board")
        return self.cap()+1-a

    def encode(self, a, b, backend="auto"):
        """Install a finite patch. Width >= a is sufficient, smaller may fit."""
        if b < 0:
            raise ValueError("negative tally")
        t = self.P*rank(b)+self.age(a)
        _, (bits,) = sample(Row(self.header), [(t, -t, 2*t+len(self.header))], backend)
        return Row(bits, self.distance()-2*t)

    def elapsed(self, a, b, value, age):
        return self.P*(rank(value)-rank(b))+age-self.age(a)


def decode(row, width, length, precision, *, level=0, ray=0):
    """Read a level at its known ray, given no initial counts or header bits.

    The measured window must include the header, the first level+precision
    taps, and the marker between the specified ray and the header.
    """
    if min(length, level) < 0 or precision < 1:
        raise ValueError("invalid length, level or precision")
    right = row.start+row.data.rfind("1")
    d = right-length-1
    first = cone(row, ray+1, d).find("1")
    if first < 0:
        raise ValueError("no marker in the observation")
    age = (d-ray-1-first)//2
    a = first//2
    raw = int(cone(row, d, right+1)[::-1], 2)
    restored = evolve(raw, (-age) % period(length))
    head = f"{restored:0{length+2}b}"[::-1]
    q = Board(width, head[1:-1])
    positions = q.offsets(level+precision)
    if (head != q.header or positions[0] != d or d-positions[level] != ray
            or age+a != q.cap(level)+1 or row.start > d-positions[-1]):
        raise ValueError("incomplete or misaligned observation")
    phase = 0
    for j, dist in enumerate(positions):
        expected = calibration(head, dist, q.P*phase+age)
        phase |= (row[d-dist] ^ expected) << j
    b = invert(level+precision, phase)
    return a, b >> level, q.data


@dataclass(frozen=True)
class Record:
    tick: int
    level: int
    ray: int
    a: int
    b: int
    flag: int
    old: int
    new: int


def replay(q, a, b, laps, precision=4, backend="auto"):
    """Read the partial first countdown, then laps complete countdowns.

    Run all requests on a single unedited orbit. Check all active levels,
    including carries that extend beyond the first level's zero decision.
    """
    if min(b, laps) < 0 or precision < 1:
        raise ValueError("invalid tally, lap count or precision")
    visits = []
    windows = []
    top = q.distance()+len(q.header)
    for v in range(b, b+laps+1):
        end = depth(v)
        for age in range(q.age(a) if v == b else 1, q.cap(end)+2):
            t = q.elapsed(a, b, v, age)
            lo = q.ray(end+precision-1)-1
            visits.append((t, v, age, lo))
            windows.extend([(t, t+lo, top-lo), (t+1, t+1+lo, top-lo)])
    used, raw = sample(q.encode(a, b, backend), windows, backend)
    out = []
    last = {}
    for i, (t, v, age, lo) in enumerate(visits):
        x, y = Row(raw[2*i], lo), Row(raw[2*i+1], lo)
        for j in range(depth(v)+1):
            remaining = q.cap(j)+1-age
            if remaining < 0:
                continue
            r = q.ray(j)
            observed = decode(x, q.width, len(q.data), precision, level=j, ray=r)
            expected = remaining, (v >> j) % (1 << precision), q.data
            if observed != expected:
                raise AssertionError(("decode", t, j, observed, expected))
            old, new, flag = x[r], y[r], x[r+2]
            if (old, new, flag) != (1 ^ (v >> j & 1), old ^ flag, int(remaining == 0)):
                raise AssertionError(("gate", t, j, old, new, flag))
            if j in last and last[j] != old:
                raise AssertionError(("reread", t, j, old, last[j]))
            last[j] = new
            if remaining and y[r-1] != x[r-1] ^ old:
                raise AssertionError(("adjacent XOR", t, j))
            start = q.distance()-2*age
            if cone(x, r+1, start+2) != "0"*(start-r-1)+"11":
                raise AssertionError(("marker", t, j))
            out.append(Record(t, j, r, remaining, observed[1], flag, old, new))
    return used, out


@dataclass(frozen=True)
class Fork:
    edit: tuple
    entry: int
    normal: int
    edited: int
    normal_xor: int
    edited_xor: int


def fork(q, a, b, j=0, backend="auto"):
    """Compare with a one-cell edit of a completed level-j write.

    The nested scan ordinarily stops at k>j. After the edit it stops at j.
    The returned arrival times are relative to the next level-j entry.
    """
    if min(b, j) < 0 or j != depth(b):
        raise ValueError("j must be the first zero bit of the old tally")
    k = depth(b+(1 << j))
    r = q.ray(j)
    time = q.cap(j)+2-q.age(a)
    edit = (time, time+r)
    entry = q.elapsed(a, b, b+(1 << j), 1)
    source = entry+q.distance()-2
    windows = [(time, time+r, 1), (entry, entry+r-1, 2), (entry+1, entry+r-1+1, 1)]
    windows.extend((entry+u, source-u-1, 2) for u in range((q.distance(k)-2)//2+1))
    windows.sort()
    initial = q.encode(a, b, backend)
    results = []
    for change, target in [(None, k), (edit, j)]:
        used, raw = sample(initial, windows, backend, flip=change)
        bits = dict(zip(windows, raw))
        old = bits[entry, entry+r-1, 2]
        delta = int(old[0]) ^ int(bits[entry+1, entry+r, 1])
        arrival = next((u for u in range((q.distance(k)-2)//2+1)
                        if bits[entry+u, source-u-1, 2] != "01"), None)
        if (bits[time, time+r, 1] != "0" or delta != int(old[1])
                or delta != int(change is not None) or arrival != (q.distance(target)-2)//2):
            raise AssertionError(("fork", target, delta, arrival, old))
        results.append((arrival, delta))
    (ordinary, f), (edited, g) = results
    return used, Fork(edit, entry, ordinary, edited, f, g)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("--width", type=int)
    parser.add_argument("--data", default="")
    parser.add_argument("--laps", type=int, default=2)
    parser.add_argument("--precision", type=int, default=4)
    parser.add_argument("--fork", type=int, help="compare a flip on this digit")
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "avx512", "avx2", "scalar", "python"))
    args = parser.parse_args()
    board = Board(args.a if args.width is None else args.width, args.data)
    if args.fork is not None:
        print(*fork(board, args.a, args.b, args.fork, args.backend))
    else:
        name, trace = replay(board, args.a, args.b, args.laps, args.precision, args.backend)
        print(name, "capacity", board.cap(), "period factor", board.P)
        print("    tick  level   ray    A  B mod 2^w  flag  old  new")
        for d in trace:
            print(f"{d.tick:8d} {d.level:6d} {d.ray:5d} {d.a:4d} {d.b:10d} "
                  f"{d.flag:5d} {d.old:4d} {d.new:4d}")
