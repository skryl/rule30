"""A four-site stored two-counter input and a stationary operand detector.

At a DECJZ the first physical write reaches site zero at a chosen
deadline. Flipping this gate changes both the readout and the decoded
branch. See README.md.
"""

import argparse
from dataclasses import dataclass

from research.compass_growth.counter_delay.compass_growth_counter_delay import group
from research.compass_growth.counter_stored.compass_growth_counter_stored import Probe, encode, observe, parse, size, tag
from research.compass_growth.counter_table.compass_growth_counter_table import Header
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.two_ray.overview.two_ray import State


def pack(table, c, t):
    return group(t)+encode(table, c)


def unpack(word):
    binary(word)
    i = t = 0
    while i < len(word) and word[i] == "1":
        if i+1 >= len(word):
            raise ValueError("truncated delay digit")
        t |= int(word[i+1]) << (i//2)
        i += 2
    if i >= len(word) or word[:i+1] != group(t):
        raise ValueError("invalid delay field")
    table, c = parse(word[i+1:])
    return table, c, t


@dataclass(frozen=True)
class Seed:
    left: int
    marker: int
    right: int

    @property
    def occupied(self):
        return self.left, self.marker, self.marker+1, self.right

    def full(self, limit=10_000_000):
        """Materialize the finite patch only when its entire span fits."""
        if self.right-self.left > limit:
            raise ValueError("patch exceeds width limit")
        return Row("1"+"0"*(self.marker-self.left-1)+"11"+"0"*(self.right-self.marker-2)+"1",
                   self.left)

    def local(self, first):
        """The isolated upper part suffices for cones to the right of left."""
        if first <= self.left:
            raise ValueError("cone reaches the far endpoint")
        return Row("11"+"0"*(self.right-self.marker-2)+"1", self.marker)

    def probe(self, flip=None):
        """Raw post-write crop, optionally flipping one physical tick-one cell."""
        if flip is not None and not self.left+1 < flip < self.right+1:
            raise ValueError("edit must be interior")

        def suffix(h):
            start = self.right+1+h.ray
            row = self.local(start-1)
            _, (word,) = sample(row, [(1, start, 1-h.ray)], "python")
            if flip is not None and start <= flip:
                j = flip-start
                word = word[:j]+str(1-int(word[j]))+word[j+1:]
            return word

        return Probe(self.right-self.left+2, suffix)

    def trace(self, stop, flip=None):
        """Stationary measurements, including the edited tick itself."""
        if stop < 0:
            raise ValueError("negative trace limit")
        row = self.local(-stop)
        _, values = sample(row, [(i, 0, 1) for i in range(stop+1)], "python",
                           flip=None if flip is None else (1, flip))
        if flip == 0 and stop >= 1:
            values[1] = str(1-int(values[1]))
        return "".join(values)


def install(word):
    table, c, t = unpack(word)
    m = c.x+c.y
    a = c.y if table[c.pc][0].endswith("Y") else c.x
    level = max(size(len(table)-1), 2*m+4)
    w = max(0, t.bit_length()-level)
    h = Header(w, tag(table, c.pc), m, 2*m+6, 2 << (w+level))
    width = w+2*(h.start+m-a+2)
    right = t-1-h.ray
    seed = Seed(right-width, t+1+2*a, right)
    if not seed.left < -seed.marker < 0 < seed.marker < seed.marker+1 < right:
        raise AssertionError("insufficient margin")
    return seed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--delay", type=int, default=7)
    args = parser.parse_args()
    table = (("decX", 0, 1), ("halt",))
    seed = install(pack(table, State(0, args.x, args.y), args.delay))
    print("occupied", seed.occupied)
    for edit in (None, args.delay):
        print("edit", edit, observe(seed.probe(edit)).gate)
        print("origin", seed.trace(seed.marker, edit))
