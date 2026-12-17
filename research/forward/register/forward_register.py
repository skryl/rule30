"""Linked Rule 30 registers. Bit j is the physical site t-j at tick t.

The small schedules are direct finite table checks. The general Lean
existence bound is much larger. Only initialization uses the inverse.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward.quarter.forward_quarter import Orbit, bit, drive, period
from research.general.orbits.orbits import EXE, sample
from research.general.ring_scan.ring_scan import bits, direct, pack, passes, push, text
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Port:
    aux: int
    side: int
    left: int
    right: int

    def __post_init__(self):
        if any(i not in (0, 1) for i in (self.aux, self.side, self.left, self.right)):
            raise ValueError("Port fields must be bits")

    @property
    def raw(self):
        b = self.left ^ self.right
        return pack((self.aux, b, b ^ self.side, self.left))

    def after(self, x):
        z = x | self.aux
        return self.left ^ (z & (1-self.side)), self.right ^ (z & self.side)


def sweep(y, u, count):
    """Return the data and the two staggered answers on each port."""
    result = []
    for i in range(count):
        z = push(y)
        zz = push(z)
        x, a, b, c, d = bits(y >> u, 5)
        port = Port(a, b ^ c, d, d ^ b)
        left = bit(zz, u+4)
        after = left, left ^ bit(z, u+2)
        if after != port.after(x):
            raise AssertionError(("addressed write", i))
        result.append((x, port, after))
        y, u = zz, u+4
    return tuple(result)


def assign(y, u, width, ports):
    """Set later operands without changing earlier events."""
    for i, port in enumerate(ports):
        z = direct(y, width, 2*i)
        a = u+4*i+1
        z = (z & ((1 << a)-1)) | (port.raw << a)
        y = pack(passes(bits(z, width), 2*i))
    return y


@dataclass(frozen=True)
class Visit:
    inputs: int
    old: int
    answer: int
    payload: int
    ports: tuple


class Board:
    def __init__(self, seed=6953, index=3, n=2, width=5, start=0, gap=16):
        self.seed = seed
        self.index = index
        self.n = n
        self.width = width
        self.start = start
        self.gap = gap
        if seed < 1 or index < 0 or n < 1 or width < 2 or start < 0 or gap < 3:
            raise ValueError("Use a nonempty seed, nonnegative offsets, n>=1, width>=2 and gap>=3")
        self.p = period(index)
        if start+gap >= self.p:
            raise ValueError("The load must occur before the next visit")
        self.markers = Orbit(seed, index+n).markers[index:]
        self.u = self.markers[-1]
        self.size = self.u+width
        self.count = (width-1)//4
        self.mask = sum(1 << j for j in self.markers[:-1]) | (((1 << width)-1) << self.u)
        self.states = []
        y = direct(seed, self.size, start)
        for k in range(1 << n):
            self.states.append(y)
            y = direct(y, self.size, self.p)
        self.phases = {self.read(y): k for k, y in enumerate(self.states)}
        if len(self.phases) != 1 << n or (y ^ self.states[0]) % (1 << (self.u+1)) != 1 << self.u:
            raise AssertionError("Inconsistent return markers")
        self.loads = [direct(x, self.size, self.gap) for x in self.states]
        self.tests = tuple(bit(x ^ z, self.u) for x, z in zip(self.states, self.states[1:]+[y]))
        self.check_table()

    def read(self, y):
        return pack(bit(y, j) for j in self.markers[:-1])

    def check_table(self):
        """Every combination of an entire lower phase and a raw payload."""
        for x in self.states:
            stem = x % (1 << self.u)
            for w in range(1 << self.width):
                y = stem | (w << self.u)
                if (direct(y, self.size, self.gap) ^ y) & self.mask:
                    raise ValueError("This interval does not return the register")
        return 1 << (self.width+self.n)

    def table(self, values):
        return tuple(values[self.phases[j]] for j in range(1 << self.n))

    def tick(self):
        values = self.loads.copy()
        for t in range(self.p-self.gap):
            controls = tuple(drive(y, self.u) for y in values)
            if sum(controls) % 2:
                return t, self.table(controls)
            values = [direct(y, self.u, 1) for y in values]
        raise AssertionError("Missing full-degree local control")

    def plant(self, inputs, word):
        if not 0 <= word < (1 << self.width) or inputs not in self.phases:
            raise ValueError("Operands exceed the register width")
        return self.loads[self.phases[inputs]] % (1 << self.u) | (word << self.u)

    def program(self, inputs, old, ports):
        if len(ports) > self.count or old not in (0, 1):
            raise ValueError("Too many ports or invalid old bit")
        y = self.plant(inputs, old)
        end = direct(y, self.size, self.p-self.gap)
        end = assign(end, self.u, self.size, ports)
        return pack(passes(bits(end, self.size), self.p-self.gap))

    def operation(self, y):
        k = self.phases[self.read(y)]
        if (y ^ self.loads[k]) % (1 << self.u):
            raise ValueError("Unknown lower phase")
        end = direct(y, self.size, self.p-self.gap)
        reload = direct(end, self.size, self.gap)
        ports = sweep(end, self.u, self.count)
        if (bit(y ^ end, self.u) != self.tests[k] or (reload ^ end) & self.mask
                or ports != sweep(reload, self.u, self.count)):
            raise AssertionError("Operation or return failed")
        return Visit(self.read(y), bit(y, self.u), bit(end, self.u), end >> self.u, ports), reload

    def link(self, later, residue, k):
        """Dates of the earlier write and receiver load, with a fixed polarity delay."""
        if (later.seed != self.seed or later.index != self.index+self.n
                or not 0 <= residue < (1 << self.n) or k < 0):
            raise ValueError("Use adjacent boards and a valid phase and visit")
        delay = 4+bit(self.states[residue] ^ later.states[0], self.u)
        i = residue+(1 << self.n)*(k+delay)
        return self.p*i+self.start, later.p*(k+8)+later.start+later.gap

    def native(self, y, visits=2):
        """Compare full raw windows at the operation and both sweeps with orbit_fast."""
        if not EXE.is_file():
            raise RuntimeError("Build orbit_fast first")
        if visits < 1:
            raise ValueError("Use a positive visit count")
        row = Row(bin(y)[2:], 1-y.bit_length())
        tick = self.tick()[0]
        dates = {k*self.p+t for k in range(visits) for t in (0, tick, tick+1)}
        for k in range(visits):
            for i in range(2*self.count+1):
                dates.update(((k+1)*self.p-self.gap+i, (k+1)*self.p+i))
        windows = [(t, t+1-self.size, self.size) for t in sorted(dates)]
        backend, replies = sample(row, windows)
        last = 0
        for (t, _, _), value in zip(windows, replies, strict=True):
            y = direct(y, self.size, t-last)
            if int(value, 2) != y:
                raise AssertionError(("native", t))
            last = t
        return backend


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--visits", type=int, default=8)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    for b in (Board(), Board(index=5, width=3)):
        print(f"P={b.p} markers={b.markers} width={b.width} gap={b.gap}")
        print(f"Net {b.table(b.tests)}, local {b.tick()}")
        y = b.loads[0]
        if args.native:
            print(b.native(y))
        for k in range(args.visits):
            v, y = b.operation(y)
            print(k, text(bits(v.inputs, b.n)), v.old, v.answer, text(bits(v.payload, b.width)), v.ports)


if __name__ == "__main__":
    main()
