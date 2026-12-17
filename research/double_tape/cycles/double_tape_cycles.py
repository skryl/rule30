#!/usr/bin/env python3
"""Exact small-scale carry transfers and a single moving trigger."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass.overview import compass
from research.double_tape.overview import double_tape as tape
from research.general.orbits.orbits import cone
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row


def marker(b):
    """One clear at 200+1818*b on period-101 stock."""
    tape._natural(b)
    j = 200+1818*b
    assert compass.stock(j) == 1
    return Row("0", start=j, left=tape._stock(j-101, 101)[::-1],
               right=tape._stock(j+1, 101))


class Strip:
    """Encode a moving interval [lo, hi] of an eventually-stock row."""

    def __init__(self, row, lo, hi, phase):
        self.lo, self.hi = lo, hi
        self.mask = (1 << (hi-lo+1))-1
        self.start = evolve(packed(cone(row, lo, hi+2*phase+1)), phase) & self.mask
        # Above hi the exact stock repeats after every 2020 ticks.
        self.upper = packed(tape._stock(hi+1+11*phase, 4040)) << (hi-lo+1)

    def advance(self, x, steps=1):
        for _ in range(steps):
            x = evolve(x | self.upper, 2020) & self.mask
        return x


def trigger(b, width):
    """Find carry rays of the isolated marker and check the half-period flips."""
    tape._natural(b, width)
    hi = 200+1818*b
    strip = Strip(marker(b), hi-64, hi, 0)
    x, previous = strip.start, 0
    rays = []
    for k in range(width):
        n = 1 << k
        x = strip.advance(x, n-previous)
        diff = x ^ strip.start
        # A narrower suffix is exact. Enlarge only if its whole word
        # has returned. The marker bound guarantees termination.
        while not diff:
            span = min(1818*n, 2*(hi-strip.lo))
            assert span > hi-strip.lo
            strip = Strip(marker(b), hi-span, hi, 0)
            x = strip.advance(strip.start, n)
            diff = x ^ strip.start
        j = strip.lo+diff.bit_length()-1
        assert hi-1818*n <= j < hi
        assert j < (rays[-1] if rays else hi)
        assert ((x >> (j-strip.lo)) & 1) != compass.stock(j)
        rays.append(j)
        previous = n
    return tuple(rays)


@dataclass(frozen=True)
class Transfer:
    source: int
    target: int
    phase_shift: int
    first_delay: int
    repeat_delay: int
    changed: tuple[int, ...]
    observations: tuple[tuple[int, int], ...]


def downstream(i, distance, *, phase=0, repeats=3):
    """Compare two actual reachable input bands on the single-marker orbit.

    Counts in the result are in 2020-tick steps. The target and every
    lower site are held fixed when the finite band is copied.
    """
    tape._natural(i, distance, phase, repeats)
    if not distance:
        raise ValueError("expected a positive digit distance")
    rays = trigger(0, i+distance+1)
    source, target = rays[i], rays[-1]
    strip = Strip(marker(0), target, 200, phase)
    stride, half = 1 << i, 1 << distance

    def digits(x):
        return tuple((x >> (j-target)) & 1 for j in rays)

    states = [strip.start]
    for _ in range(2*half-1):
        states.append(strip.advance(states[-1], stride))
    first = digits(states[0])
    goal = tuple(v ^ int(k == i) for k, v in enumerate(first))
    offset, = [m for m, state in enumerate(states) if digits(state) == goal]
    assert offset % 2 == 1
    diff = states[offset] ^ states[0]
    changed = tuple(j for j in range(target, 201) if (diff >> (j-target)) & 1)
    assert changed[-1] == source and target < changed[0]

    def raw(n):
        return states[n % (2*half)] & 1

    a = next(a for a in range(1, half) if raw(offset*a) != raw(offset*(a+1)))
    x, y = states[0], states[offset]
    observations = []
    for j in range(repeats):
        delay = stride*(offset*a if j == 0 else half)
        x, y = strip.advance(x, delay), strip.advance(y, delay)
        assert (x ^ y) & 1
        observations.append((x & 1, y & 1))
    return Transfer(source, target, stride*offset, stride*offset*a,
                    stride*half, changed, tuple(observations))


def controlled(i, phase=0):
    """Use either reachable band with both independent target values."""
    tape._natural(i, phase)
    rays = trigger(0, i+2)
    strip = Strip(marker(0), rays[-1], 200, phase)
    results = []
    for x in (strip.start, strip.advance(strip.start, 1 << i)):
        source = (x >> (rays[i]-rays[-1])) & 1
        for target in (0, 1):
            y = strip.advance((x & ~1) | target, 1 << i)
            results.append((source, target, y & 1))
    assert len({p ^ q ^ result for p, q, result in results}) == 1
    assert len({(p, q) for p, q, _ in results}) == 4
    return results


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source", type=int)
    parser.add_argument("distance", type=int)
    parser.add_argument("--phase", type=int, default=0)
    args = parser.parse_args()
    print(downstream(args.source, args.distance, phase=args.phase))
    print(controlled(args.source, phase=args.phase))
