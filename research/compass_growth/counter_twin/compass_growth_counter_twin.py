"""Symmetric placement of the sealed Rule 30 comparator.

The two input orders have exactly the same physical size and
detector deadline. A raw ray distinguishes the two width clocks.
"""

import argparse
from dataclasses import dataclass, replace
from math import isqrt

from research.compass_growth.counter_seal import compass_growth_counter_seal as seal
from research.compass_growth.counter_stored.compass_growth_counter_stored import Probe, observe
from research.two_ray.overview.two_ray import advance


def valuation(n):
    if n < 0:
        raise ValueError("negative amount")
    return (n & -n).bit_length()-1 if n else 0


@dataclass(frozen=True)
class Layout(seal.Layout):
    phase: int

    @property
    def key(self):
        return self.scale-self.phase

    @property
    def scale(self):
        return 13+103*(self.tick+1)+self.pivot+2


def layout(x, y):
    old = seal.layout(x, y)
    high, low = max(x, y), min(x, y)
    unit = 2 << high
    label = unit*(2*low+1)
    scale = 13+103*(old.tick+1)+old.pivot+2
    phase = (scale-label) % (2*unit*unit)
    return Layout(old.start, old.tick, old.pivot, old.mark, phase)


def unpack(right):
    if right < 0:
        raise ValueError("negative right endpoint")
    key = isqrt(right//143)
    w = valuation(key)
    high, low = w-1, (key >> (w+1)) % (1 << w)
    if high < low:
        raise ValueError("invalid unordered pair")
    d = layout(high, low)
    t = right-143*key*key-d.scale
    if key != d.key or not 0 <= t <= d.tick+1:
        raise ValueError("invalid endpoint date")
    return high, low, t


def sense(right, word):
    """One live higher cell tells which of the two clocks to use."""
    high, low, t = unpack(right)
    difference = high-low
    j = valuation(difference)
    pivot = seal.depth(j)
    if len(word) <= pivot:
        raise ValueError("probe outside the supplied suffix")
    small = layout(high, low).start+t
    reduced = small % (2 << j)
    expected = advance(1, reduced, (2 << pivot)-1) >> pivot
    actual = int(word[-1-pivot])
    return small+(difference if expected != actual else 0), pivot


def scan(right, word):
    age, _ = sense(right, word)
    report = observe(Probe(2*age, lambda h: word[h.ray-1:]))
    return report, seal.plan(report.table, report.gate.target, 2*age)-age


def replay(x, y, backend="auto"):
    d = layout(x, y)
    old = seal.replay(x, y, backend)
    visits = []
    for gate in old.visits:
        right = d.pos(gate.tick)
        absolute, pivot = sense(right, gate.post)
        if absolute != d.start+gate.tick or pivot >= -gate.read.gate.port:
            raise AssertionError(("clock pivot", pivot, absolute))
        if scan(right, gate.post) != (gate.read, gate.rest):
            raise AssertionError("current instruction")
        visits.append(replace(gate, right=right))
    last = visits[-1]
    edited = str(1-last.read.gate.bit)+last.post[1:]
    if scan(last.right, edited)[0] != old.alternative:
        raise AssertionError("edited decision")
    return replace(old, layout=d, visits=tuple(visits))


def swapped(x, y, backend="auto"):
    a, b = replay(x, y, backend), replay(y, x, backend)
    if (a.layout.key, a.layout.target, a.layout.arrival) != (
            b.layout.key, b.layout.target, b.layout.arrival):
        raise AssertionError("asymmetric layout")
    if x != y:
        pivot = seal.depth(valuation(abs(x-y)))
        left, right = a.visits[-1], b.visits[-1]
        if left.right != right.right or left.tick != right.tick:
            raise AssertionError("asymmetric final visit")
        for s, t in ((left.pre, right.pre), (left.post, right.post)):
            if s[-pivot:] != t[-pivot:] or s[-1-pivot] == t[-1-pivot]:
                raise AssertionError("rightmost discrepancy")
        if a.first == b.first:
            raise AssertionError("identical detector outcomes")
    return a, b


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "python", "scalar", "avx2", "avx512"))
    args = parser.parse_args()
    try:
        first, second = swapped(args.x, args.y, args.backend)
    except ValueError as error:
        parser.error(str(error))
    print("common last X tick", first.layout.tick)
    print("common far deadline", first.layout.arrival)
    for answer in (first, second):
        gate = answer.visits[-1]
        age, pivot = sense(gate.right, gate.post)
        print(gate.read.gate.state, "clock pivot", pivot, "measured age", age,
              "last X output", gate.read.gate.bit, "nearby first hit", answer.first)
