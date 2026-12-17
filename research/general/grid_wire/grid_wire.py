"""Independent Rule 30 cone replay for the GridWire proofs.

The initial tape is literal. No predicted gate outputs or state histories
enter a cone. The output listener waits for the first adjacent highs.
"""

import argparse
from dataclasses import dataclass


@dataclass(frozen=True)
class Cone:
    """Space increases with the packed bit index. Bounds are inclusive."""

    lo: int
    hi: int
    bits: int

    def __getitem__(self, site):
        if not self.lo <= site <= self.hi:
            raise IndexError("outside the exact cone")
        return self.bits >> (site - self.lo) & 1

    def replace(self, site, value):
        if value not in (0, 1):
            raise ValueError("a cell must be binary")
        return Cone(self.lo, self.hi, self.bits ^ ((self[site] ^ value) << (site - self.lo)))

    def flip(self, site):
        return self.replace(site, 1 - self[site])

    def step(self):
        width = self.hi - self.lo - 1
        if width < 1:
            raise ValueError("no three-cell neighborhood remains")
        y = self.bits
        return Cone(self.lo + 1, self.hi - 1, (y ^ ((y >> 1) | (y >> 2))) & ((1 << width) - 1))

    def advance(self, ticks):
        if ticks < 0:
            raise ValueError("time must be nonnegative")
        y = self
        for _ in range(ticks):
            y = y.step()
        return y

    def read(self, east, count):
        return tuple(self[east - i] for i in range(count))


def run(at, ticks, west=-4, east=52):
    """Run a cone that contains [west, east] at *every* tick."""
    if west > east or ticks < 0:
        raise ValueError("invalid cone")
    lo, hi = west - ticks, east + ticks
    word = int("".join(str(at(i)) for i in range(hi, lo - 1, -1)), 2)
    y = Cone(lo, hi, word)
    yield y
    for _ in range(ticks):
        y = y.step()
        yield y


def binary(w):
    if set(w) - {"0", "1"}:
        raise ValueError("expected a binary word")
    return tuple(map(int, w))


def carrier(w):
    """Toggle site -j relative to the period-seven background for w[j]=1."""
    bits = binary(w)

    def at(i):
        return int(i % 7 == 0) ^ (bits[-i] if 0 <= -i < len(bits) else 0)

    return at


def packet(m, data, tail=""):
    if m < 0 or len(data) not in (3, 5):
        raise ValueError("expected a nonnegative distance and three or five data bits")
    return carrier("0" * (112 * m + 5) + "1" + data + tail)


def clock_side(i):
    return int(-1 <= i <= 3)


def alternating(w):
    bits = binary(w)

    def at(i):
        if i > -30:
            return clock_side(i)
        if not i % 2:
            return 1
        j = (-31 - i) // 2
        return bits[j] if j < len(bits) else 0

    return at


def count_start(n, data, tail=""):
    if n < 0 or len(data) != 3:
        raise ValueError("expected a nonnegative count and three data bits")
    b, c, d = binary(data)
    register = (1, 1, b, 1, c, d) + binary(tail)
    origin = -31 - 4 * n

    def at(i):
        if i > -30:
            return clock_side(i)
        if 0 <= origin - i < len(register):
            return register[origin - i]
        return int(i % 2 == 0)

    return at


def delay(y, i=1):
    return 1 + y[i + 1]


def operand(y, i=1):
    return (y[i - 2] ^ (1 - y[i - 1])) if y[i + 1] else y[i - 1]


def lit(y):
    return bool((y[4] and y[6]) or (y[10] and y[13]))


def first_pair(rows):
    """The listener knows only one location and one previous sample."""
    prev = 0
    for t, y in enumerate(rows):
        if prev and y[1]:
            return t - 1
        prev = y[1]
    return None


def peres(b, c, d):
    return b, b ^ c, d ^ (b & c)


def turn(b, c, d, e, f):
    return 1 - b, 1 - (b ^ c), b ^ c ^ d, d ^ e, f ^ ((1 - b) & (1 - d))


def five(m, b, c, d, e, f):
    g = e ^ (m % 2)
    return f ^ (d & (1 - b) & (1 - c)) ^ (g & (d ^ ((1 - b) & c)))


def value(b, c, d):
    return (1 + b + 2 * c) % 4 + 4 * d


def report(m, data, tail=""):
    """Use a finite simulation horizon, recording only a fixed set of sites."""
    x = packet(m, data, tail)
    rows = iter(run(x, 112 * m + 56))
    k = first_pair(rows)
    if k is None:
        raise RuntimeError("missing first pair")
    observed = {}
    for t, y in enumerate(rows, k + 2):
        if t in (k + 2, k + 3, k + 4, k + 6):
            observed[t] = y[1]
        if t == k + 4:
            first = y.read(3, 3)
        if t == k + 51:
            return k, first, y.read(50, 3), observed
    raise RuntimeError("the second gate was not observed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--distance", type=int, default=2, help="number of 112-cell intervals")
    parser.add_argument("--data", default="11010", help="three or five literal data bits")
    parser.add_argument("--tail", default="", help="additional literal tape bits")
    args = parser.parse_args()
    k, first, second, observed = report(args.distance, args.data, args.tail)
    print(f"First 11 at site 1, ticks {k} and {k + 1}")
    print(f"First register {first}, sites (3, 2, 1) at tick {k + 4}")
    print(f"Second register {second}, sites (50, 49, 48) at tick {k + 51}")
    for t, bit in observed.items():
        print(f"Site 1 at tick {t} = {bit}")


if __name__ == "__main__":
    main()
