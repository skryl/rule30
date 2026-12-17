#!/usr/bin/env python3
"""Read arbitrary binary precision on the marked three-bit register trajectory."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay.guard.double_relay_guard import _bits
from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.probe_distance.double_tape_probe_distance import STEP, _header, _profile, _reading, _windows_at, countdown
from research.double_tape.probe_wheel.double_tape_probe_wheel import _digit, code
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Counter:
    taps: tuple
    masks: tuple
    heads: tuple

    @property
    def width(self):
        return 3+len(self.taps)

    @property
    def start(self):
        return self.taps[-1] if self.taps else -10

    @property
    def size(self):
        return -2-self.start

    def word(self, age):
        """Exact [start,-3] prefix. A half-period toggles only the bottom cell."""
        _natural(age)
        q, r = divmod(age, len(self.heads))
        return self.heads[r] ^ (q & 1)

    def read(self, word):
        """Use just the current three base rays and the current tap bits."""
        _natural(word)
        u = word >> (self.size-8)
        r = (-(_digit(u)+4*(u & 1))) % 8
        for k, (j, mask) in enumerate(zip(self.taps, self.masks)):
            b = (word >> (j-self.start) & 1) ^ mask[r]
            r += (8 << k)*b
        return r

    def install(self, age, count, *, left="0", tail=None):
        high = countdown(0, count, tail=tail)
        return Row(_bits(self.word(age), self.size)+high.data, self.start, left, high.right)


def _drive(size):
    return tuple(int(c) << size for c in _profile(0))*5


def _states(size, count):
    """Unmarked Rule 30 on the lower strip, with exact eastern boundary."""
    drive = _drive(size)
    mask = (1 << size)-1
    x = code(0, False) << (size-8)
    yield x
    for _ in range(count):
        for pair in drive:
            x |= pair
            x = (x ^ (x >> 1 | x >> 2)) & mask
        yield x


def load(age, count, backend="auto"):
    """Full finite western patch for an age, with no read width fixed."""
    _natural(age, count)
    high = countdown(0, count)
    zero = Row("1111"+_bits(_header(0), 13), -6, "0", _stock(-5, 101))
    t = STEP*age
    west = sample(zero, [(t, -6-t, 4+2*t)], backend)[1][0]
    if not west.startswith("1"):
        raise AssertionError("incorrect western edge")
    return Row(west+high.data, -6-2*t, "0", high.right)


@lru_cache(maxsize=8)
def calibrate(width):
    """Discover the rightmost changes, doubling the search window if needed."""
    _natural(width)
    if width < 3:
        raise ValueError("the base register has three bits")
    if width == 3:
        return Counter((), (), tuple(code((-i) % 8, False) for i in range(4)))
    size = max(14, 2*width+4)
    while True:
        states = tuple(_states(size, 1 << (width-1)))
        shifts = tuple((states[8 << k] ^ states[0]).bit_length()-1 for k in range(width-3))
        if min(shifts) >= 0:
            break
        size *= 2
    taps = tuple(j-size-2 for j in shifts)
    if any(u <= v for u, v in zip((-10,)+taps, taps)):
        raise AssertionError("rightmost changes should be strictly descending")
    masks = tuple(tuple(x >> j & 1 for x in states[:8 << k]) for k, j in enumerate(shifts))
    heads = tuple(x >> shifts[-1] for x in states[:-1])
    return Counter(taps, masks, heads)


@dataclass(frozen=True)
class Visit:
    tick: int
    raw: str
    residue: int
    zero: bool
    written: int
    wire: int


def observe(counter, row, count, backend="auto", *, flips=()):
    """Exact marked orbit. Optional visit indices toggle only the highest bit."""
    flips = tuple(flips)
    _natural(count, *flips)
    if any(i >= count for i in flips):
        raise ValueError("edit before a surviving return")
    windows = []
    changes = [(i*STEP, i*STEP+counter.start) for i in flips]
    for i in range(count+1):
        t = i*STEP
        windows += [(t, t+counter.start, counter.size), *_windows_at(i, 0),
                    (t+16, t+6, 4), (t+17, t+8, 1)]
    words = iter(sample(row, windows, backend, flips=changes)[1])
    expected = None
    visits = []
    modulus = 1 << counter.width
    for i in range(count+1):
        raw = next(words)
        value = counter.read(packed(raw))
        if packed(raw) != counter.word(value) or (expected is not None and value != expected):
            raise AssertionError(f"counter word or increment mismatch at visit {i}")
        if _reading(words) != (0, int(i < count), int(i == count)):
            raise AssertionError("wrong geometric zero test")
        written = _digit(packed(next(words)))
        wire = int(next(words))
        if written != (-value-(i < count)) % 4 or wire != int(written == 0):
            raise AssertionError("wrong low-digit write or carry wire")
        visits.append(Visit(i*STEP, raw, value, i == count, written, wire))
        expected = (value+1+flips.count(i)*(modulus//2)) % modulus
    return tuple(visits)


def _last_open(word, size):
    """Last tick at which changing the neighbor reaches the lowest ray."""
    mask = (1 << size)-1
    last = None
    for t, pair in enumerate(_drive(size)):
        if not word & 4:
            last = t
        word |= pair
        word = (word ^ (word >> 1 | word >> 2)) & mask
    return last


@dataclass(frozen=True)
class Coupling:
    taps: tuple
    ages: tuple
    before: tuple
    after: tuple
    branch: int
    tick: int
    site: int
    changed: int


def couple(k, age=0, backend="auto"):
    """Replay a natural coupling pair and the single-site path intervention."""
    _natural(k, age)
    counter = calibrate(5+k)
    p = 8 << k
    target = counter.start

    def bit(a):
        return counter.word(a) & 1

    a, b = next((a, a+j) for a in range(age, age+p) for j in (p, 3*p)
                if bit(a) == bit(a+j) and bit(a+1) != bit(a+j+1))
    rows = [counter.install(r, 1) for r in (a, b)]
    u, v = (observe(counter, row, 1, backend) for row in rows)
    j = counter.taps[-2]-target
    if (packed(u[0].raw) ^ packed(v[0].raw)).bit_length() != j+1:
        raise AssertionError("incorrect rightmost difference")
    before = (int(u[0].raw[0]), int(v[0].raw[0]))
    after = (int(u[1].raw[0]), int(v[1].raw[0]))
    if before[0] != before[1] or after[0] == after[1]:
        raise AssertionError("no natural coupling")
    for branch, r in enumerate((a, b)):
        t = _last_open(counter.word(r), counter.size)
        if t is None:
            continue
        site = target+1+t
        windows = [(s, target+s, counter.size) for s in range(t, STEP+1)]
        old = sample(rows[branch], windows, backend)[1]
        new = sample(rows[branch], windows, backend, flip=(t, site))[1]
        if old[0][2] != "0" or old[0] != new[0] or any(
                packed(x) ^ packed(y) != 3 for x, y in zip(old[1:], new[1:])):
            raise AssertionError("the one-cell path did not persist")
        return Coupling(counter.taps[-2:], (a, b), before, after, branch,
                        t, site, int(new[-1][0]))
    raise AssertionError("at least one branch must have an open gate")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("age", type=int)
    parser.add_argument("count", type=int)
    parser.add_argument("--width", type=int, default=5)
    parser.add_argument("--flip", type=int, action="append", default=[])
    parser.add_argument("--couple", type=int, metavar="LAYER")
    args = parser.parse_args()
    c = calibrate(args.width)
    print("rays", (-7, -8, -10)+c.taps)
    for visit in observe(c, c.install(args.age, args.count), args.count, flips=args.flip):
        print(visit)
    if args.couple is not None:
        print(couple(args.couple, args.age))


if __name__ == "__main__":
    main()
