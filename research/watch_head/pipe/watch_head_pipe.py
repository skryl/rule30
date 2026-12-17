"""Two pairs of 512-tick writes and the unbounded scan they control."""

import argparse
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head.contact.watch_head_contact import Source

STEP = 512
PERIOD = 4*STEP
KEY = 0x785FFBE7DA20
PROGRAM = f"{KEY:b}"[::-1][1:]


@dataclass(frozen=True)
class State:
    a: int
    y: int
    z: int
    u: int
    v: int
    r: int
    t: int

    def __post_init__(self):
        if any(type(b) is not int or b not in (0, 1) for b in self.bits):
            raise ValueError("expected seven bits")

    @property
    def bits(self):
        return self.a, self.y, self.z, self.u, self.v, self.r, self.t

    @property
    def word(self):
        return "".join(map(str, reversed(self.bits)))+PROGRAM

    def row(self, payload="", left="0"):
        return Row(binary(payload)+self.word, -2-len(payload), left)

    @property
    def first(self):
        return 2 if self.a else 3

    @property
    def second(self):
        return self.y if self.a else self.z

    def advance(self):
        a, y, z, u, v, r, t = self.bits
        i = 16*a+8*y+4*z+2*u+v
        dr = 0xFA50CC00 >> i & 1
        dt = 0xF9C9AFF60939C69C >> (2*i+r) & 1
        h = self.second
        return State(1-a, y ^ (1-a), z ^ a, u ^ h, v ^ (1-h), r ^ dr, t ^ dt)


def start(y, z, r=0, t=0):
    return State(0, y, z, 0, 1, r, t)


def _check(row, checks, backend):
    checks.sort()
    used, raw = sample(row, [(t, t+j, len(bits)) for t, j, bits in checks], backend)
    for (t, j, bits), s in zip(checks, raw):
        if s != bits:
            raise AssertionError((t, j, bits, s))
    return used


def replay(state, sweeps=8, payload="", *, left="0", backend="auto"):
    """Compare all 53 controlled cells after every forward sweep."""
    if sweeps < 1:
        raise ValueError("need a positive number of sweeps")
    row = state.row(payload, left)
    trace = [state]
    for _ in range(sweeps):
        trace.append(trace[-1].advance())
    checks = [(STEP*k, -2, s.word) for k, s in enumerate(trace)]
    return _check(row, checks, backend), trace


def columns(state):
    """Compute one update spatially, integrating 512-bit temporal columns.

    A column with initial bit b has next bit equal to its current bit
    XOR the OR of the two preceding columns. The last integrated bit
    is the new value. This check uses neither transition mask.
    """
    mask = (1 << (STEP+1))-1
    a = b = 0
    out = []
    for symbol in reversed(state.word):
        x = ((a | b) << 1) | int(symbol)
        shift = 1
        while shift <= STEP:
            x ^= x << shift
            shift *= 2
        a, b = x & mask, a
        out.append(str(a >> STEP))
    return "".join(reversed(out))


def source(y, z):
    return Source(start(y, z).word[2:], PERIOD)


def _cross(checks, tick, d, old):
    for j in range(1, d+1):
        value = old if j == d else 0
        checks.append((tick+j//2, -j, str(value ^ (1-j%2))))
    checks.append((tick+(d+1)//2, -d, str(1-old)))


def memory(y, z, i, old, visits=2, payload="", *, left="0", backend="auto"):
    """Allow an arbitrary bit at a chosen slot and any payload behind it."""
    if i < 0 or old not in (0, 1) or visits < 1:
        raise ValueError("expected a nonnegative index, a bit and a positive visit count")
    src = source(y, z)
    gate = y | z
    level = i+gate
    d = src.distances(level+1)[-1]
    if i == 0 and d != 2:
        raise AssertionError(("first slot", gate, d))
    data = binary(payload)+str(int(old))+"0"*(d-1)+src.header
    row = Row(data, -len(payload)-d, left)
    stride = PERIOD << level
    checks = []
    for m in range(visits+1):
        tick = stride*m
        bit = old ^ (m & 1)
        checks.append((tick, -d, str(bit)+"0"*(d-1)+src.header))
        _cross(checks, tick, d, bit)
        if m < visits:
            checks.append((tick+STEP, -1, f"0{z}{z}{z}{1-y}1"))
            checks.append((tick+2*STEP, 0, f"{z ^ y}{z ^ (1-y)}"))
            checks.append((tick+PERIOD, -1, str(gate)))
    used = _check(row, checks, backend)
    phases = range(0, visits*stride+1, PERIOD)
    _, windows = sample(row, [(t, t-d+1, d) for t in phases], backend)
    hits = [t for t, raw in zip(phases, windows) if raw == "0"*(d-1)+"1"]
    if hits != list(range(0, visits*stride+1, stride)):
        raise AssertionError(("visits", hits))
    return used, d, hits


def code(y, z, n):
    """Compute the entire finite patch of the encoded natural number."""
    if n < 0:
        raise ValueError("negative count")
    src = source(y, z)
    w = int(src.header[::-1], 2)
    steps = (PERIOD << (y | z))*(n+1)
    for _ in range(steps):
        w = (w << 2) ^ ((w << 1) | w)
    return Row(f"{w:0{2*steps+len(src.header)}b}"[::-1], -2*steps)


def counter(y, z, n=0, rounds=2, backend="auto"):
    """Verify the entire active region and carry tests at each common return."""
    if rounds < 1:
        raise ValueError("need a positive round count")
    initial = code(y, z, n)
    checks = []
    for k in range(rounds+1):
        t = 2*PERIOD*k
        q = n+k*(2-(y | z))
        expected = code(y, z, q)
        checks.append((t, expected.start, expected.data))
        j = ((q+1) & -(q+1)).bit_length()-1
        d = source(y, z).distances(j+1+(y | z))[-1]
        _cross(checks, t, d, 1)
    return _check(initial, checks, backend)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="?", default="10", help="YZ, in that order")
    parser.add_argument("--slot", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if len(binary(args.inputs)) != 2:
        parser.error("supply both Y and Z")
    y, z = map(int, args.inputs)
    used, states = replay(start(y, z), backend=args.backend)
    print(used, "  tick  A Y Z U V R T")
    for k, s in enumerate(states):
        print(f"{STEP*k:11d}", *s.bits)
    _, depth, visits = memory(y, z, args.slot, 1, backend=args.backend)
    print("slot", args.slot, "ray", -depth, "visits", visits)
