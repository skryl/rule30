"""Signed Rule 30 walk with computed reversals and a stationary zero word."""
import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass.duplex.compass_duplex import Reader
from research.compass.four_signed.compass_four_signed import inverse
from research.general.orbits.orbits import cone, sample
from research.quick.jump.quick_jump import PERIOD
from research.general.rule30.rule30 import Row


TICKS = 64
PROGRAM = f"{0x1cdd69:021b}"[::-1]
MIDDLE = f"{0x1e6207:021b}"[::-1]
MARKER = "011100001101010101"
LEFT = "".join(map(str, PERIOD))
GAPS = (10, 8)+(10,)*12+(8,)


def rewind(length=2263):
    """Reconstruct the left rail from its clock schedule and final period."""
    rail = [PERIOD[i % len(PERIOD)] for i in range(length)]
    clock = [int(i+1 < gap) for gap in GAPS for i in range(gap)]
    for a in reversed(clock):
        b = 0
        for i, old in enumerate(rail):
            rail[i] = a
            a, b = old ^ (a | b), a
    return "".join(map(str, rail))


RAIL = rewind()[::-1]


def seed(u):
    if u not in (0, 1):
        raise ValueError("expected a binary orientation")
    return Row(RAIL + f"0000{1-u}10" + PROGRAM, 1-len(RAIL), left=LEFT)


@dataclass(frozen=True)
class Port:
    c: int
    h: int
    b: int
    d: int

    @classmethod
    def from_raw(cls, word):
        return cls(*map(int, word[::-1]))

    def raw(self):
        return f"{self.d}{self.b}{self.h}{self.c}"

    def prepare(self):
        return Port(self.c, self.h ^ self.c, self.b, self.d ^ (1-self.c))

    def apply(self):
        return Port(1-self.c, self.h, self.b ^ self.h, self.d ^ self.b)

    def trend(self):
        return self.b ^ (self.h & (1-self.c))

    def offset(self):
        return 3*self.c if self.h else 2-self.c

    def decode(self, z, width):
        return (2*self.trend()-1)*((z-self.offset())//2) % (1 << width)


@dataclass(frozen=True)
class State:
    h: int
    b: int
    y: int

    def __post_init__(self):
        if self.h not in (0, 1) or self.b not in (0, 1):
            raise ValueError("expected binary controller bits")

    def advance(self):
        r = self.h ^ (self.y % 2)
        return State(r, self.b ^ r, self.y + (2*self.b-1))

    def port(self):
        return Port(self.y % 2, int(self.h), int(self.b), self.y//2 % 2)

    def rank(self):
        q = self.port()
        return 2*(2*q.trend()-1)*self.y + q.offset()


def install(s, backend="auto"):
    """Compile controller bits and a signed word into a finite patch."""
    row = seed(s.port().trend())
    z = s.rank()
    tick = TICKS*z
    if z < 0:
        start = row.start + 928*z
        data = inverse(-tick, cone(row, start, 29), backend)
    else:
        start = row.start - 157*z
        _, (data,) = sample(row, [(tick, start+tick, 29-start)], backend)
    return Row(data, start+tick, left=LEFT)


def evolve(word, ticks):
    for _ in range(ticks):
        word ^= (word >> 1) | (word >> 2)
    return word


@lru_cache(maxsize=16)
def calibrate(u, width=7):
    """Calibrate rank bits with two seed choices and forward steps only."""
    if width < 1:
        raise ValueError("expected a positive width")
    depth = max(12, 3*width)
    while True:
        phases = [int(cone(seed(u), 8-depth, 29)[::-1], 2)]
        for _ in range(1, 1 << width):
            phases.append(evolve(phases[-1], TICKS))
        indices = tuple(depth-(phases[0] ^ phases[1 << i]).bit_length()
                        for i in range(width))
        if max(indices) < depth:
            break
        depth *= 2
    if min(indices) < 0 or sorted(set(indices)) != list(indices):
        raise AssertionError("carry addresses out of order")
    direct, serial = [], []
    for word in phases:
        direct.append("".join(str(word >> (depth-1-i) & 1) for i in indices))
        serial.append("".join(str(evolve(word, i) >> (depth-1-i) & 1) for i in indices))
    if len(set(direct)) < len(direct) or len(set(serial)) < len(serial):
        raise AssertionError("ambiguous rank")
    return Reader(indices, tuple(direct), tuple(serial))


def replay(s, rounds=12, width=6, backend="auto"):
    """Independently check every sampled cell by ordinary Rule 30."""
    if rounds < 0 or width < 1:
        raise ValueError("expected nonnegative rounds and a positive width")
    reader = calibrate(s.port().trend(), width+1)
    origin = TICKS*s.rank()
    windows = [(t, -17, 18, ("alarm", t)) for t in range(rounds*TICKS+1)]
    for n in range(rounds+1):
        tick = TICKS*n
        for d in ((0, 50) if n < rounds else (0,)):
            windows.append((tick+d, origin+tick+d+4, 25, ("port", n, d)))
        for i, delay in enumerate(reader.indices):
            windows.append((tick, origin+tick+7-delay, 1, ("raw", n, i)))
            windows.append((tick+delay, origin+tick+7, 1, ("serial", n, i)))
    windows.sort()
    _, output = sample(install(s, backend), [w[:3] for w in windows], backend)
    cells = {w[3]: bits for w, bits in zip(windows, output)}
    hits = [t for t in range(rounds*TICKS+1) if cells["alarm", t] == MARKER]
    records, expected = [], []
    for n in range(rounds+1):
        word = cells["port", n, 0]
        q = Port.from_raw(word[:4])
        if q != s.port() or word[4:] != PROGRAM or TICKS*s.rank() != origin+TICKS*n:
            raise AssertionError(("start", n, q, s))
        if n < rounds:
            mid = cells["port", n, 50]
            decision = Port.from_raw(mid[:4])
            if decision != q.prepare() or mid[4:] != MIDDLE:
                raise AssertionError(("mid", n, mid, q))
            if decision.apply().raw() + PROGRAM != cells["port", n+1, 0]:
                raise AssertionError(("end", n, decision))
        bits = []
        for mode in ("raw", "serial"):
            readings = "".join(cells[mode, n, i] for i in range(width+1))
            z = reader.read(readings, serial=(mode == "serial"))
            if z != s.rank() % (2 << width) or q.decode(z, width) != s.y % (1 << width):
                raise AssertionError((mode, n, s, z, readings))
            bits.append(readings)
        if s.y == 0:
            expected.append(TICKS*n)
        records.append((TICKS*n, s, *bits))
        s = s.advance()
    if hits != expected:
        raise AssertionError(("alarm", hits, expected))
    return hits, records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("value", type=int, nargs="?", default=-2)
    parser.add_argument("--memory", type=int, choices=[0, 1], default=1)
    parser.add_argument("--direction", type=int, choices=[0, 1], default=0)
    parser.add_argument("--width", type=int, default=6)
    parser.add_argument("--rounds", type=int, default=12)
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "scalar", "avx2", "avx512", "python"])
    args = parser.parse_args()
    start = State(args.memory, args.direction, args.value)
    hits, records = replay(start, args.rounds, args.width, args.backend)
    print("Tap delays", calibrate(start.port().trend(), args.width+1).indices)
    print("   tick    Y   CHBD   raw      serial")
    for t, state, direct, serial in records:
        print(f"{t:7d} {state.y:4d}   {state.port().raw()[::-1]}   {direct}  {serial}")
    print("All zero reports through tick", TICKS*args.rounds, hits)
