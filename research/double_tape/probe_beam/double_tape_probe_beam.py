#!/usr/bin/env python3
"""Single-cell reader moving zero or one site east per physical Rule 30 tick."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_tape.overview.double_tape import _natural
from research.double_tape.probe_drive.double_tape_probe_drive import _input, _step, seed
from research.double_tape.probe_duo.double_tape_probe_duo import DEMO
from research.double_tape.probe_mirror.double_tape_probe_mirror import TICK, _Widen
from research.double_tape.probe_sweep.double_tape_probe_sweep import Watch
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Sensor:
    watch: Watch
    west: int
    residue: int


@dataclass(frozen=True)
class Boundary:
    sensor: Sensor
    visit: int


@dataclass
class Trace:
    boundaries: list
    samples: list

    def confirm(self, backend="auto"):
        """Verify every sampled bit on one independently evolved cone."""
        requests = [(t, x, 1) for t, x, _ in self.samples]
        used, rows = sample(seed("fast", True), requests, backend)
        for (tick, site, bit), row in zip(self.samples, rows):
            if int(row) != bit:
                raise AssertionError(f"wrong bit at tick {tick}, site {site}")
        return used


class _Beam:
    """Exact finite suffix of one uninterrupted orbit, used only by the simulator."""

    def __init__(self, size):
        self.size = size
        self.word = _input("fast", True, 0) << size
        self.tick = 0
        self.samples = []

    def advance(self, ticks):
        if ticks < 0:
            raise AssertionError("measurement exceeded its deadline")
        x = self.word
        for _ in range(ticks):
            x = _step(x)
        self.word = x
        self.tick += ticks

    def read(self, d):
        if d >= self.size:
            raise _Widen
        value = self.word >> (self.size-1-d) & 1
        self.samples.append((self.tick, self.tick-7-d, value))
        return value


def _search(row, d, w):
    """Compare the two half-period samples, moving one ray west only after failure."""
    for _ in range(256*w):
        a = row.read(d)
        row.advance(TICK*(w//2))
        b = row.read(d)
        row.advance(TICK*(w//2))
        if a != b:
            return d
        d += 1
    raise AssertionError("missing changing ray")


def _wait(row, d, w, residue):
    """Time consecutive zeros on the single physical trajectory."""
    low = 0
    m = d//2
    for elapsed in range(TICK*w+m):
        low = 0 if row.read(d) else low+1
        if elapsed >= m and (elapsed-m) % TICK == 0:
            q = (elapsed-m)//TICK
            if (residue+q) % 16 == 0 and low > m:
                row.advance(TICK*2*w-elapsed)
                return q
        row.advance(1)
    raise AssertionError("no enlarged zero")


def _act(row, s, instr):
    """Run an externally selected instruction based on the chronological readings."""
    op = instr[0]
    u = s.watch
    c, r, w = u.c, u.r, 2*u.c
    lead = u.lead(op)
    row.advance(TICK*lead)
    d = _search(row, s.west, w)
    q = _wait(row, d, w, (s.residue+lead) % 16)

    wait = q % c
    x_zero = q % r == 0
    y_zero = wait == 0 or c < wait+r
    label, k, l = u.pc, u.k, u.l
    residual = 0
    if op == "incX":
        label = instr[1]
        if x_zero:
            residual = q+2*(c-wait)-r
            k += 1
    elif op == "incY":
        label = instr[1]
        if y_zero:
            residual = c*(1+(0 < q <= c))
            l += 1
    elif op == "decX":
        label = instr[2 if x_zero else 1]
        if not x_zero:
            residual = c-1
    elif op == "decY":
        label = instr[2 if y_zero else 1]
        if not y_zero:
            residual = c-r
    row.advance(TICK*residual)
    spent = lead+(d-s.west+3)*w+residual
    return Sensor(Watch(label, k, l), d, (s.residue+spent) % 16)


def replay(program, x, y, steps, *, start=0, size=32):
    """Evolve the fixed finite seed and observe each requested instruction."""
    _natural(x, y, steps, start, size)
    if not size or start >= len(program):
        raise ValueError("positive strip width and a valid starting label required")
    for instr in program:
        if not instr or len(instr) != {"incX": 2, "incY": 2, "decX": 3,
                                      "decY": 3, "halt": 1}.get(instr[0]):
            raise ValueError("invalid instruction")
        _natural(*instr[1:])
        if any(j >= len(program) for j in instr[1:]):
            raise ValueError("invalid branch label")
    u = Watch(start, (x//8).bit_length(), y.bit_length())
    initial = x+u.r*y
    while True:
        row = _Beam(size)
        row.advance(TICK*initial)
        s = Sensor(u, 0, initial % 16)
        trace = Trace([Boundary(s, initial)], row.samples)
        try:
            for _ in range(steps):
                s = _act(row, s, program[s.watch.pc])
                trace.boundaries.append(Boundary(s, row.tick//TICK))
            return trace
        except _Widen:
            size *= 2


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--confirm", action="store_true")
    args = p.parse_args()
    trace = replay(DEMO, 7, 1, 5)
    for point in trace.boundaries:
        s = point.sensor
        print("visit", point.visit, "pc", s.watch.pc, "R", s.watch.r, "C", s.watch.c,
              "ray", -7-s.west, "phase", s.residue)
    print("bits read", len(trace.samples))
    if args.confirm:
        print("full cone", trace.confirm())


if __name__ == "__main__":
    main()
