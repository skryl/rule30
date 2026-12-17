"""Replay the two-control unbounded scans and the two-record operation."""

import argparse
from dataclasses import dataclass
from functools import cached_property

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head.contact.watch_head_contact import Source


def _bits(*data):
    if any(type(b) is not int or b not in (0, 1) for b in data):
        raise ValueError("expected binary digits")
    return "".join(map(str, data))


def _check(row, checks, backend):
    """Each check uses (tick, ray, expected) in the right-moving frame."""
    checks.sort()
    used, raw = sample(row, [(t, t+j, len(v)) for t, j, v in checks], backend)
    for (t, j, v), got in zip(checks, raw):
        if v != got:
            raise AssertionError((t, j, v, got))
    return used


def _cross(checks, t, d, old):
    for k in range(1, d+1):
        bit = old if k == d else 0
        checks.append((t+k//2, -k, str(bit ^ (1-k%2))))
    checks.append((t+(d+1)//2, -d, str(1-old)))


def write_at(d):
    if d < 1:
        raise ValueError("expected a positive distance")
    return d//2 + (7 if d%8 == 0 else 6 if d%8 == 4 else 2 if d%4 == 1 else 3)


@dataclass(frozen=True)
class Gate:
    a: int
    b: int
    index: int

    def __post_init__(self):
        _bits(self.a, self.b)
        if self.index < 0:
            raise ValueError("negative level")

    @property
    def header(self):
        return _bits(1, self.a, self.b)

    @property
    def g(self):
        return self.a & self.b

    @cached_property
    def slots(self):
        return tuple(d-2 for d in Source().distances(self.index+3)[1:])

    @property
    def gap(self):
        return self.slots[self.index]

    @property
    def spacing(self):
        return 2 << self.index

    @property
    def depth(self):
        return self.slots[self.index+1] if self.g else self.gap+2

    @property
    def period(self):
        return self.spacing << self.g

    def row(self, old, payload="", *, deep=False, left="0"):
        d = self.depth if deep else self.gap
        data = binary(payload)+_bits(old)+"0"*(d-1)+self.header
        return Row(data, -d-len(payload), left)

    def code(self, n):
        """Finite seed for logical count n, by ordinary left-edge evolution."""
        if n < 0:
            raise ValueError("negative count")
        w = int(self.header[::-1], 2)
        t = self.period*(n+1)
        for _ in range(t):
            w = (w << 2) ^ ((w << 1) | w)
        return Row(f"{w:0{2*t+3}b}"[::-1], -2*t)


def replay(gate, old, rounds=2, payload="", *, left="0", backend="auto"):
    """Check each early write, next launch and reread of the near record."""
    if rounds < 1:
        raise ValueError("need a positive round count")
    row = gate.row(old, payload, left=left)
    d = gate.gap
    checks = []
    for m in range(rounds+1):
        t = m*gate.spacing
        bit = old ^ (gate.g & m)
        checks.append((t, -d, str(bit)+"0"*(d-1)+gate.header))
        _cross(checks, t, d, bit)
        if m < rounds:
            checks.append((t+write_at(d), -d, str(bit ^ gate.g)))
            if d >= 17:
                checks.append((t+5, -7, str(1-gate.g)))
    return _check(row, checks, backend)


def branch(gate, old, rounds=2, payload="", *, left="0", backend="auto"):
    """Check the chosen return and every intervening two-tick launch."""
    if rounds < 1:
        raise ValueError("need a positive round count")
    row = gate.row(old, payload, deep=True, left=left)
    d, k, p = gate.gap, gate.depth, gate.period
    checks = []
    for m in range(rounds+1):
        t = m*p
        bit = old ^ (m & 1)
        checks.append((t, -k, str(bit)+"0"*(k-1)+gate.header))
        _cross(checks, t, k, bit)
        if m < rounds:
            checks.append((t+write_at(d), -d, str(gate.g)))
            checks.append((t+gate.spacing, -d, str(gate.g)))
            _cross(checks, t+gate.spacing, d, gate.g)
    used = _check(row, checks, backend)
    ticks = range(0, rounds*p+1, 2)
    _, raw = sample(row, [(t, t-k+1, k) for t in ticks], backend)
    hits = [t for t, w in zip(ticks, raw) if w == "0"*(k-1)+"1"]
    if hits != list(range(0, rounds*p+1, p)):
        raise AssertionError(("schedule", hits))
    return used, hits


def count(gate, n=0, rounds=4, backend="auto"):
    """Check the whole active support and each carry test at the common clock."""
    if rounds < 1:
        raise ValueError("need a positive round count")
    initial = gate.code(n)
    checks = []
    for m in range(rounds+1):
        t = m*2*gate.spacing
        u = n+m*(2-gate.g)
        expected = gate.code(u)
        checks.append((t, expected.start, expected.data))
        level = gate.index+gate.g+((u+1) & -(u+1)).bit_length()-1
        d = Source(gate.header, 2).distances(level+1)[-1]
        _cross(checks, t, d, 1)
    return _check(initial, checks, backend)


SWEEP = 2048


@dataclass(frozen=True)
class Pair:
    a: int
    b: int
    y: int
    s: int
    z: int
    w: int
    v: int
    u: int = 0

    @property
    def g(self):
        return self.a & self.b

    @property
    def word(self):
        return _bits(self.u, self.v, self.w, self.z, self.s, self.y)+"0"*26+_bits(1, self.a, self.b)

    def row(self, payload="", left="0"):
        return Row(binary(payload)+self.word, -32-len(payload), left)

    @property
    def read(self):
        return self.z ^ (1-self.y | self.s)

    @property
    def chosen(self):
        return self.y if self.g else self.z

    @property
    def other(self):
        return self.z if self.g else self.y

    @property
    def output(self):
        return self.w if self.g else self.u

    def advance(self):
        y, s, z, w, v = self.y, self.s, self.z, self.w, self.v
        if self.g:
            dv = 1-w if y else s & (1-z)
            if y:
                du = z & (1-w) if s else v ^ ((1-z) & (1-w))
            else:
                du = v ^ (z & (1-w)) if s else (1-w) ^ z
            dw = self.read
        else:
            dv = (1-w) ^ (s & (y ^ z))
            if y:
                du = v if s else z | w
            else:
                du = (1-z) | w if s else z ^ v
            dw = s
        return Pair(self.a, self.b, y ^ self.g, s ^ self.g, z ^ (1-self.g),
                    w ^ dw, v ^ dv, self.u ^ du)


def sweeps(state, steps=2, payload="", *, left="0", backend="auto"):
    """Check all controls, registers and raw gate outputs on a single orbit."""
    if steps < 1:
        raise ValueError("need a positive sweep count")
    row = state.row(payload, left)
    trace, checks = [], []
    for m in range(steps+1):
        t = m*SWEEP
        trace.append(state)
        checks.append((t, -32, state.word))
        if m < steps:
            checks.extend([(t+15, -25, str(1-state.g)), (t+15, -29, str(state.read))])
            state = state.advance()
    return _check(row, checks, backend), trace


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--level", type=int, default=9)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for a in range(2):
        for b in range(2):
            gate = Gate(a, b, args.level)
            backend, hits = branch(gate, 1, backend=args.backend)
            print(backend, gate.header, "gate", -gate.gap, "data", -gate.depth, "visits", hits)
            _, states = sweeps(Pair(a, b, 0, 1, 1, 1, 0), backend=args.backend)
            print("      UVWZSY", " -> ".join(state.word[:6] for state in states))
