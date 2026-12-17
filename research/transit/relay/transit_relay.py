"""Sixteen recurring gates with one physical output and an unbounded suffix."""

import argparse
from dataclasses import dataclass
from functools import cache
from subprocess import run

from research.transit.instruction.transit_instruction import ROOT
from research.transit.sense.transit_sense import advance
from research.transit.west.transit_west import bits, check


SEED = 0x781830
COMMON = 0x43A4A4


def derive() -> tuple[tuple[int, int], ...]:
    """Find the latest matching entries before the common output at tick 253."""
    frames = [SEED]
    for _ in range(1023):
        frames.append(advance(frames[-1], 1))
    library = {}
    inputs = (0, 3, 2, 1)  # order of U + 2V at the four rounds
    for t in range(252, -1, -1):
        rows = frames[t::256]
        word = rows[0] & ~11
        if not all(x & ~1 == word + 8*(k % 2)+2*(k//2) for x, k in zip(rows, inputs)):
            continue
        gate = sum((x & 1) << k for x, k in zip(rows, inputs))
        library.setdefault(gate, (253-t, word))
    return tuple(library[g] for g in range(16))


LIBRARY = derive()
TAGS = {w >> 5 & 31: g for g, (_, w) in enumerate(LIBRARY)}


@dataclass(frozen=True)
class State:
    u: int
    v: int
    t: int
    high: int

    def __post_init__(self):
        if not {self.u, self.v, self.t} <= {0, 1} or self.high < 0:
            raise ValueError("three binary inputs and a nonnegative high register required")

    def program(self, gate: int) -> int:
        return LIBRARY[gate][1] + 8*self.u + 2*self.v + self.t

    def result(self, gate: int) -> int:
        return self.t ^ (gate >> (self.u+2*self.v) & 1)

    def merged(self, gate: int) -> int:
        return COMMON + 8*self.u + 2*self.v + self.result(gate)

    def phase(self) -> int:
        return self.u+2*(self.u ^ self.v)

    def event(self, gate: int) -> int:
        return LIBRARY[gate][0] + 3 + 256*(3-self.phase())

    def rank(self, gate: int) -> int:
        return 8*self.high + 4*self.result(gate) + self.phase()

    def step(self, gate: int):
        u, v = 1-self.u, self.v ^ (1-self.u)
        hit, b = self.u & (1-self.v), self.result(gate)
        return State(u, v, b ^ hit ^ (gate >> (u+2*v) & 1), self.high + (hit & b))

    def encode(self, gate: int) -> tuple[int, int]:
        """Complete finite row and the offset of ray zero."""
        time = 256*self.rank(gate)+253-LIBRARY[gate][0]
        zero = 2*time-4
        return advance(SEED << zero, time), zero


@cache
def depths(width: int) -> tuple[int, ...]:
    """Distances of the high addresses from ray zero."""
    if width < 1:
        raise ValueError("positive width required")
    room = 32
    while True:
        x = y = SEED << room
        ds = []
        for i in range(width):
            y = advance(y, 2048 << max(i-1, 0))
            if x == y:
                break
            ds.append(room+1-(x ^ y).bit_length())
        if len(ds) == width:
            return tuple(ds)
        room *= 2


def decode(x: int, zero: int, width: int) -> tuple[int, State]:
    """Read all inputs and the requested precision from a single row."""
    header = x >> zero
    gate = TAGS[header >> 5 & 31]
    u, v, t = header >> 3 & 1, header >> 1 & 1, header & 1
    s = State(u, v, t, 0)
    if s.program(gate) != header:
        raise ValueError("unrecognized header")
    ds = depths(width)
    base, high = SEED << ds[-1], 0
    for i, d in enumerate(ds):
        ref = advance(base, 2048*high + 256*s.rank(gate) + 253-LIBRARY[gate][0])
        b = x >> (zero-d) & 1 if d <= zero else 0
        if b != ref >> (ds[-1]-d) & 1:
            high |= 1 << i
    return gate, State(u, v, t, high)


def event(x: int) -> bool:
    """Twelve literal cells from ray 1 through ray 12."""
    return x >> 1 & 4095 == 0xC18


def verify(gate: int, s: State, backend: str = "auto") -> str:
    """No initialization condition on the low 32 physical cells."""
    delay, _ = LIBRARY[gate]
    b, readout = s.result(gate), s.event(gate)
    x = (s.program(gate) << 32) | 0x31415926
    qs = [(delay, 32, 23, s.merged(gate)),
          (256, 32, 23, s.step(gate).program(gate)),
          (readout, 32, 13, 0x1830 + 1-b), (readout+2, 32, 1, b)]
    return check(bits(x, 55+2*max(readout+2, 256)), qs, backend)


def intervention(gate: int, s: State, backend: str = "auto") -> tuple[int, int]:
    """Isolate dependence on the common output by one diagnostic edit."""
    delay, _ = LIBRARY[gate]
    t = s.event(gate)
    seed = bits(s.program(gate), 23+2*t)
    values = []
    for edit in ([], ["--flip", str(delay), "0"]):
        out = run([ROOT / "orbit_fast", backend, *edit], input=f"{seed}\n{t} 0 13\n",
                  text=True, capture_output=True, check=True)
        x = int(out.stdout.splitlines()[1][::-1], 2)
        if not event(x):
            raise RuntimeError("detector failed at release")
        values.append(1-(x & 1))
    return tuple(values)


def replay(levels: int = 6, backend: str = "auto") -> str:
    """One autonomous orbit through complete register returns and deep writes."""
    ds = depths(levels+1)
    zero = ds[-1]+1
    qs = []
    for rank in range(8 << levels):
        base = 256*rank
        u, v = rank % 2, (rank ^ (rank >> 1)) % 2
        value = rank >> 2 & 1
        for g, (delay, _) in enumerate(LIBRARY):
            t = value ^ (g >> (u+2*v) & 1)
            s = State(u, v, t, rank//8)
            qs.append((base+253-delay, zero, 23, s.program(g)))
        qs.append((base+253, zero, 23, COMMON+8*u+2*v+value))
        launch = base + 256
        if rank % 4 == 3:
            qs.append((launch, zero, 13, 0x1830 + 1-value))
            qs.append((launch+2, zero, 1, value))
        if rank % 8 == 7:
            high = rank//8
            for i, d in enumerate(ds):
                old = 1-(high >> i & 1)
                distance = 4+d
                qs.extend(((launch, zero-d, 1, old),
                           (launch+distance//2, zero-d, 1, old ^ (1-distance%2)),
                           (launch+(distance+1)//2, zero-d, 1, 1-old)))
                if old:
                    break
    width = max(pos+n+2*t for t, pos, n, _ in qs)
    return check(bits(SEED << zero, width), qs, backend)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--gate", type=int, choices=range(16), default=8)
    p.add_argument("--bits", default="110", help="three bits in U,V,T order")
    p.add_argument("--high", type=int, default=3)
    p.add_argument("--levels", type=int, default=6)
    args = p.parse_args()
    s = State(*map(int, args.bits), args.high)
    g = args.gate
    print(f"Gate {g}   delay {LIBRARY[g][0]}   first decision {s.event(g)}")
    print("Round   Code     UVT   Result   High   Next high")
    for k in range(8):
        nxt = s.step(g)
        verify(g, s)
        print(f"{k:>5}   {s.program(g):06x}   {s.u}{s.v}{s.t}      {s.result(g)}"
              f"     {s.high:>4}   {nxt.high:>9}")
        s = nxt
    print("Native replay", replay(args.levels))
    print("Diagnostic, ordinary then edited", intervention(g, s))


if __name__ == "__main__":
    main()
