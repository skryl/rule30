"""Replay a two-tick Rule 30 gate feeding a recurring unbounded register.

Rays 0, 1, 2, 3 hold V, Q, E, D respectively. Increasing Python bit
positions correspond to increasing ray numbers. The extra 'left'
bits in a window are the beginning of the negative memory rays.
"""

import argparse
from functools import cache
from itertools import product
from subprocess import run
from typing import NamedTuple

from research.transit.instruction.transit_instruction import ROOT

PROGRAM = 0x13ccc5ad6c4fd6227393df3bb06d0aebb036b1e09ae721cec6
PERIOD = 128
LAP = PERIOD*8
WIDTH = PROGRAM.bit_length()+4


def advance(w: int, t: int) -> int:
    for _ in range(t):
        w ^= w >> 1 | w >> 2
    return w


RAILS = (PROGRAM, advance(PROGRAM, PERIOD))


class Port(NamedTuple):
    s: int
    d: int
    e: int
    q: int
    v: int

    @property
    def command(self) -> int:
        return self.d & (self.e == self.q)

    @property
    def carry(self) -> int:
        return self.command & (1-self.v)

    @property
    def code(self) -> int:
        return 8*self.d+4*self.e+2*self.q+self.v

    @property
    def word(self) -> int:
        return RAILS[self.s] << 4 | self.code

    def step(self) -> 'Port':
        return Port(1-self.s, self.d ^ self.s, self.e ^ (1-self.d),
                    self.q ^ ((1-self.s) & (self.d == self.e)), self.v ^ self.command)

    def next_rise(self) -> tuple[int, 'Port']:
        p = self
        for n in range(8):
            if p.carry:
                return n, p
            p = p.step()
        raise RuntimeError("missing rising command")

    @property
    def root(self) -> int:
        return self.next_rise()[1].word

    @property
    def address(self) -> int:
        return distance(self.root, 0)

    @property
    def head(self) -> int:
        return 4-self.address


PORTS = tuple(Port(*z) for z in product(range(2), repeat=5))


@cache
def distance(root: int, digit: int) -> int:
    """Find the rightmost ray changed in one 2^digit block of laps."""
    t = LAP << digit
    k = 16
    while k <= 4*t:
        z = advance(root << k, t) ^ (root << k)
        if z:
            return k-z.bit_length()+1
        k *= 2
    raise RuntimeError("missing carry")


def source(p: Port, h: int, left: int) -> int:
    """Right suffix of the exact finite patch at the starting gate."""
    if h < 0 or left < 0:
        raise ValueError("nonnegative high register and left width required")
    wait, a = p.next_rise()
    return advance(a.word << left, LAP*(h+1)-PERIOD*wait)


def port(x: int, left: int) -> Port:
    w = x >> left
    s = 1-(w >> 5 & 1)
    if w >> 4 != RAILS[s]:
        raise ValueError("outside a gate")
    return PORTS[16*s+(w & 15)]


def decode(x: int, left: int, precision: int) -> tuple[Port, int]:
    p = port(x, left)
    wait, a = p.next_rise()
    y = advance(x, PERIOD*wait)
    phase = 0
    for i in range(precision):
        k = distance(a.root, i)
        if k > left:
            raise ValueError("window ends inside memory")
        z = advance(a.root << k, LAP*phase)
        phase |= ((y >> (left-k) ^ z) & 1) << i
    return p, (phase-1) % (1 << precision)


@cache
def pads() -> int:
    """Regenerate the Lean table using even high register zero."""
    value = 0
    for i, p in enumerate(PORTS):
        k = p.address
        value |= (source(p, 0, k) % (1 << k)) << (8*i)
    return value


def replay(x: int, width: int, times: tuple[int, ...], backend: str) -> list[int]:
    data = f"{x:0{width}b}"[::-1]+"0"*(2*max(times))+"\n"
    queries = "".join(f"{t} 0 {width}\n" for t in times)
    trace = run([ROOT / "orbit_fast", backend], input=data+queries, text=True,
                capture_output=True, check=True)
    rows = [int(line[::-1], 2) for line in trace.stdout.splitlines()[1:]]
    if len(rows) != len(times):
        raise RuntimeError("short trace")
    return rows


def samples(x: int, width: int, stop: int, backend: str) -> list[int]:
    if backend == "python":
        rows = [x]
        for _ in range(stop):
            rows.append(advance(rows[-1], 1))
        return rows
    return replay(x, width, tuple(range(stop+1)), backend)


def verify(p: Port, h: int, count: int, backend: str = "auto") -> tuple[int, ...]:
    """Verify retained low writes, carry probes, high writes and all clock marks."""
    left = max(64, distance(p.root, 3))
    stop = PERIOD*count+16
    rows = samples(source(p, h, left), WIDTH+left, stop, backend)
    stops = []
    for t, row in enumerate(rows):
        if (row >> (left+4) in RAILS) != (t % PERIOD == 0):
            raise RuntimeError("clock mismatch")
    for n in range(count):
        t = n*PERIOD
        x, y, z = rows[t], rows[t+2], rows[t+PERIOD]
        u = p.step()
        if port(x, left) != p or port(z, left) != u or y >> left & 15 != u.code:
            raise RuntimeError("gate return mismatch")
        k = p.address
        bias = pads() >> (8*(16*p.s+p.code)) & 1
        if ((x >> (left-k) ^ bias) & 1) != (h & 1):
            raise RuntimeError("cache mismatch")
        if decode(x, left, 3) != (p, h % 8):
            raise RuntimeError("high register mismatch")
        selected = 1 if x >> (left+2) & 3 == 3 else 3
        for head in (p.head, selected):
            reaches = (x >> (left+head-3)) & 15 == 8
            if reaches != bool(p.carry):
                raise RuntimeError("false or missed high pulse")
        if p.carry:
            top = ((h+1) & -(h+1)).bit_length()-1
            tap = distance(p.root, top)
            stop_at = p.head+tap
            if tap > left or t+(stop_at+1)//2 >= len(rows):
                raise ValueError("carry beyond replay window")
            if (y ^ z) >> (left-k) & 1 or (y >> (left-k) & 1) != (h & 1):
                raise RuntimeError("first write lost at the next operation")
            for j in range(1, stop_at+1):
                bit = left+p.head-j
                old = (rows[t+j//2] >> bit & 1) ^ (1-j%2)
                new = rows[t+(j+1)//2] >> bit & 1
                if old != (j == stop_at) or new != 1-old:
                    raise RuntimeError("crossing mismatch")
            stops.append(-tap)
        h += p.carry
        p = u
    if rows[count*PERIOD] != source(p, h, left):
        raise RuntimeError("high memory progression mismatch")
    return tuple(stops)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(f"Program length {WIDTH-4}, first addresses",
          [p.address for p in PORTS if p.carry])
    print(f"Pads {pads():x}")
    for p, h in product(PORTS, (2, 3)):
        verify(p, h, 8, args.backend)
    print("Checked 64 eight-operation runs")
    for p in PORTS:
        if p.carry:
            stops = verify(p, 3, 40, args.backend)
            print(f"S={p.s} E={p.e} stops {stops}")
