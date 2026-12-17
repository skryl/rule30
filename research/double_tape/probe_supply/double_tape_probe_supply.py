#!/usr/bin/env python3
"""A finite Rule 30 patch, physical carry contacts and live zero windows."""

from argparse import ArgumentParser
from dataclasses import dataclass, field
from functools import lru_cache

from research.double_relay.guard.double_relay_guard import _bits
from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.probe_distance.double_tape_probe_distance import STEP, _header, _profile
from research.general.rule30.rule30 import Row

BASE = STEP * 8


def seed():
    """No eastern marker or western commands."""
    return Row("1111"+_bits(_header(0), 13), -6, "0", _stock(-5, 101))


def _repeat(bits, size):
    word = int(bits[::-1], 2)
    n = len(bits)
    while n < size:
        word |= word << n
        n *= 2
    return word & ((1 << size)-1)


def _column(first, a, b, mask):
    """Temporal bit t+1 is temporal bit t XOR the two eastern inputs' OR."""
    x = (((a | b) << 1) | first) & mask
    n = 1
    while n < mask.bit_length():
        x ^= (x << n) & mask
        n *= 2
    return x


@dataclass(frozen=True)
class Contact:
    stage: int
    lower: int
    upper: int
    prior: int
    control_xor: int
    receiver_xor: int
    offset: int

    def date(self, b, d, m=0):
        _natural(b, d, m)
        if max(b, d) > 1:
            raise ValueError("expected two bits")
        first = self.stage if b else 2*self.stage*self.prior
        return first+2*self.stage*((d ^ self.prior)+2*m)


@dataclass(frozen=True)
class Orbit:
    taps: tuple
    ticks: int
    columns: dict = field(repr=False)

    def bit(self, j, t):
        if not 0 <= t <= self.ticks:
            raise ValueError("tick outside the computed history")
        return self.columns[j] >> t & 1

    def gate(self, j, t):
        return self.bit(j+1, t) | self.bit(j+2, t)

    def window(self, k, t):
        """Read every tick of the zero window plus the following write."""
        _natural(k, t)
        j = self.taps[k]
        q = (-7-j)//2
        self.bit(j, t+q+1)
        return _bits(self.columns[j] >> t & ((1 << (q+2))-1), q+2)

    def test(self, k, age):
        _natural(age)
        s = self.window(k, BASE*age)
        return len(set(s[:-1])) == 1

    def contact(self, k):
        """Find the last equality of the two real receiving histories."""
        _natural(k)
        p = BASE << k
        j, i = self.taps[k:k+2]
        prior = self.bit(i, p)
        other = 2*p*prior
        self.bit(i, max(p, other)+p)
        col = self.columns[i]
        same = ~((col >> p) ^ (col >> other)) & ((1 << p)-1)
        u = same.bit_length()-1
        if u < 0 or self.gate(i, other+u) == self.gate(i, p+u):
            raise AssertionError("missing physical contact")
        return Contact(p, j, i, prior, self.gate(i, other+u), self.bit(i, p+u) ^ prior, u)

    def flip(self, j, t):
        """Flip site j+t at tick t, then recompute every affected column."""
        if j > -3 or j < self.taps[-1]:
            raise ValueError("edit outside the lower strip")
        self.bit(j, t)
        cols = self.columns.copy()
        mask = (1 << (self.ticks+1))-1
        cols[j] ^= mask ^ ((1 << t)-1)
        for i in range(j-1, self.taps[-1]-1, -1):
            cols[i] = _column(cols[i] & 1, cols[i+1], cols[i+2], mask)
        return Orbit(self.taps, self.ticks, cols)


@lru_cache(maxsize=2)
def orbit(depth, until=None):
    """Integrate exact columns through tap depth, discovering rays from the seed."""
    _natural(depth)
    last = BASE << depth
    if until is None:
        until = 2*last
    _natural(until)
    if until < last:
        raise ValueError("need the last opening to locate its tap")
    mask = (1 << (until+1))-1
    profile = _profile(0)
    cols = {-2+i: _repeat("".join(str(int(c) >> i & 1) for c in profile), until+1)
            for i in (0, 1)}
    taps = []
    for j in range(-3, -7-2*last, -1):
        first = int(j >= -6)
        col = _column(first, cols[j+1], cols[j+2], mask)
        cols[j] = col
        if col >> (BASE << len(taps)) & 1 != first:
            taps.append(j)
            if len(taps) == depth+1:
                break
    if len(taps) != depth+1:
        raise AssertionError("missing tap before the leftmost one")
    return Orbit(tuple(taps), until, cols)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("depth", type=int, nargs="?", default=3)
    args = p.parse_args()
    rows = orbit(args.depth)
    print("rays", rows.taps)
    for k in range(args.depth):
        print(rows.contact(k))
    if args.depth >= 2:
        c = rows.contact(0)
        t = c.stage+c.offset+1
        edited = rows.flip(c.upper, t)
        print("edit at tick", t, "site", c.upper+t)
        for k in range(2, args.depth+1):
            u = BASE << k
            print("tick", u, "ray", rows.taps[k], "natural", rows.window(k, u),
                  "edited", edited.window(k, u))


if __name__ == "__main__":
    main()
