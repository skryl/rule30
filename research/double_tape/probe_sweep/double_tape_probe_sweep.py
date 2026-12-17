#!/usr/bin/env python3
"""One moving bit reader for two externally timed Rule 30 counters."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape.probe_drive.double_tape_probe_drive import _input, _step, seed
from research.double_tape.probe_duo.double_tape_probe_duo import DEMO
from research.double_tape.probe_mirror.double_tape_probe_mirror import TICK
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed


def block(w):
    return w*(256*w+262)


def head(w, t):
    """Ray position at visit t of the measurement window."""
    t %= block(w)+1
    distance = min(t//w, 256*w+3)-max(0, t-w*(256*w+4))
    return -3-max(0, distance)


def pulse(w, read):
    """Return the zero flag using at most one actual bit at any visit."""
    if not (read(0) and read(w) and read(3*w)):
        return False
    if w == 8:
        return True
    for i in range(256*w):
        t = (i+4)*w
        if read(t):
            return False
        if read(t+w//2):
            return True
    return False


def listen(w, read):
    """Measure the first successful sweep. Unneeded later bits are ignored."""
    for q in range(w):
        if pulse(w, lambda t: read((block(w)+1)*q+t)):
            return q
    raise AssertionError("no zero observed in a complete pass")


@dataclass(frozen=True)
class Watch:
    pc: int
    k: int
    l: int

    @property
    def r(self):
        return 8 << self.k

    @property
    def c(self):
        return self.r << self.l

    def lead(self, op):
        if op == "incX":
            return 2*self.c+1
        if op == "incY":
            return 2*self.c+self.r
        return 0


def respond(u, instruction, read):
    """The only row input is the chronological stream read(t) of single bits."""
    c, r, w = u.c, u.r, 2*u.c
    op = instruction[0]
    q = listen(w, read)
    lo = q % r == 0
    d = q % c
    hi = d == 0 or c < d+r
    k, l = u.k, u.l
    pc = u.pc
    delay = u.lead(op)+w
    if op == "incX":
        pc = instruction[1]
        if lo:
            delay += q+max(0, 2*(c-d)-r)
            k += 1
    elif op == "incY":
        pc = instruction[1]
        if hi:
            delay += c*(1+(0 < q <= c))
            l += 1
    elif op == "decX":
        pc = instruction[2 if lo else 1]
        if not lo:
            delay += c-1
    elif op == "decY":
        pc = instruction[2 if hi else 1]
        if not hi:
            delay += c-r
    elif op != "halt":
        raise ValueError("unknown instruction")
    return Watch(pc, k, l), delay+w*block(w)


@dataclass(frozen=True)
class Sample:
    visit: int
    ray: int
    period: int
    value: int


@lru_cache(maxsize=256)
def _cycle(ray):
    """External simulator only. Find a genuine return of the entire finite suffix."""
    initial = _input("fast", True, 0)
    word = initial << (-6-ray) if ray < -6 else initial >> (ray+6)
    origin = word
    bits = []
    while True:
        bits.append(word & 1)
        for _ in range(TICK):
            word = _step(word)
        if word == origin:
            return tuple(bits)


class Orbit:
    """Supply the reader with physical bits by exact periodic suffix acceleration."""

    def __init__(self):
        self.samples = []

    def window(self, start, w):
        def read(t):
            if not 0 <= t < w*(block(w)+1):
                raise AssertionError("out-of-window read")
            ray = head(w, t)
            visit = start+t
            history = _cycle(ray)
            value = history[visit % len(history)]
            self.samples.append(Sample(visit, ray, len(history), value))
            return value
        return read

    def confirm(self, backend="auto"):
        """Check every suffix return and reduced bit at actual Rule 30 ticks."""
        checks = {}
        for a in self.samples:
            t = TICK*a.period
            seed_word = _input("fast", True, 0)
            expected = seed_word << (-6-a.ray) if a.ray < -6 else seed_word >> (a.ray+6)
            checks[(t, t+a.ray, 23-a.ray)] = expected
            s = TICK*(a.visit % a.period)
            checks[(s, s+a.ray, 1)] = a.value
        windows = sorted(checks)
        name, strings = sample(seed("fast", True), windows, backend)
        for window, text in zip(windows, strings):
            if packed(text) != checks[window]:
                raise AssertionError(f"discrepancy at {window}")
        return name


@dataclass(frozen=True)
class Boundary:
    watch: Watch
    visit: int


def replay(program, x, y, steps, *, start=0):
    """Run an external reader against one fixed seed, with no interventions."""
    _natural(x, y, steps, start)
    if start >= len(program):
        raise ValueError("invalid initial label")
    for instr in program:
        if not instr or len(instr) != {"incX": 2, "incY": 2, "decX": 3,
                                      "decY": 3, "halt": 1}.get(instr[0]):
            raise ValueError("invalid instruction")
        _natural(*instr[1:])
        if any(j >= len(program) for j in instr[1:]):
            raise ValueError("invalid branch label")
    row = Orbit()
    u = Watch(start, (x//8).bit_length(), y.bit_length())
    date = x+u.r*y
    trace = [Boundary(u, date)]
    for _ in range(steps):
        instr = program[u.pc]
        bits = row.window(date+u.lead(instr[0]), 2*u.c)
        u, duration = respond(u, instr, bits)
        date += duration
        trace.append(Boundary(u, date))
    return trace, row


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--confirm", action="store_true")
    args = p.parse_args()
    trace, orbit = replay(DEMO, 7, 1, 5)
    for x in trace:
        print("visit", x.visit, "pc", x.watch.pc, "R", x.watch.r, "C", x.watch.c)
    print("bits read", len(orbit.samples), "largest return", max(a.period for a in orbit.samples))
    if args.confirm:
        print("return and bit checks", orbit.confirm())


if __name__ == "__main__":
    main()
