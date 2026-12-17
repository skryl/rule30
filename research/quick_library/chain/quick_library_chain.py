"""Trace a chain of physical conditional writes through successive carry levels."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits import orbits
from research.quick_library.braid import quick_library_braid as braid
from research.quick_library.pulse.quick_library_pulse import evolve
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row, binary


BASE = braid.row(0, [])
LOW = -braid.WIDTH
FIRST = int(orbits.cone(BASE, LOW, 32)[::-1], 2)
DELAYS = (36, 3, 5, 17, 4, 28, 9, 7, 2, 8, 22, 46, 16, 6, 32, 1)


def period(level):
    return 192 << level


@lru_cache(maxsize=512)
def state(tick):
    """The full upper half above LOW. Each tick only uses data farther east."""
    return evolve(FIRST, tick)


def bit(z, i):
    if i < LOW:
        raise ValueError("observation below the finite replay window")
    return z >> (i-LOW) & 1


@lru_cache(maxsize=64)
def ray(level):
    diff = state(period(level)) ^ FIRST
    if not diff:
        raise ValueError("the first differing ray is below the replay window")
    return LOW + diff.bit_length()-1


@dataclass(frozen=True)
class Stage:
    level: int = 0
    base: int = 0

    @property
    def p(self):
        return period(self.level)

    @property
    def source(self):
        return ray(self.level)

    @property
    def target(self):
        return ray(self.level+1)

    def load(self, m):
        return self.base + self.p*m

    def read(self, m):
        return bit(state(self.load(m)), self.source)

    def memory(self, m, i):
        return bit(state(self.load(m)), ray(self.level+i))

    def number(self, word):
        m = 0
        for i, v in enumerate(binary(word)):
            if self.memory(m, i) != int(v):
                m += 1 << i
        return m

    def child(self, a):
        return Stage(self.level+1, self.base+rule(self).delay+1+(a ^ self.read(0))*self.p)


ROOT = Stage()


@dataclass(frozen=True)
class Rule:
    delay: int
    sign: int
    gate: int


@lru_cache(maxsize=512)
def rule(c):
    """Compare adjacent visits and take the first unequal update mask."""
    assert c.target < c.source
    z, y = state(c.base), state(c.base+c.p)
    shift = c.target+1-LOW
    for delay in range(c.p):
        u, v = z >> shift & 3, y >> shift & 3
        if bool(u) != bool(v):
            return Rule(delay, c.read(0) ^ bool(u), (u | v) & 1)
        z, y = evolve(z, 1), evolve(y, 1)
    raise AssertionError("the two intervals gave identical masks")


def request(c, a, operands, tail="", after=0):
    """Build the visit number backwards from the requested terminal memory."""
    if a not in (0, 1) or after < 0:
        raise ValueError("expected a bit and a nonnegative visit bound")
    phases = []
    for v in binary(operands):
        phases.append(a ^ c.read(0))
        a, c = int(v) ^ a ^ rule(c).sign, c.child(a)
    m = c.number(str(a)+binary(tail)) + (after << (len(tail)+1))
    for phase in reversed(phases):
        m = 2*m + phase
    return m


def prepared(m):
    """Finite left patch at a chosen root visit. No later edits are made."""
    if m < 0:
        raise ValueError("negative visit")
    width = 548*m
    z = int(orbits.cone(BASE, -width, 32)[::-1], 2)
    return Row(bits(evolve(z, ROOT.load(m)), width+32), -width, BASE.left, "0")


def compare(c, m):
    """Separate diagnostic. Reverse the phase only in the intervening band."""
    z, other = state(c.load(m)), state(c.load(m+1))
    mask = (1 << (c.source-LOW+1)) - (1 << (c.target-LOW+1))
    y = z ^ ((z ^ other) & mask)
    assert bit(y, c.source) != bit(z, c.source)
    for _ in range(rule(c).delay+1):
        assert bit(y, c.target) == bit(z, c.target)
        y, z = evolve(y, 1), evolve(z, 1)
    assert bit(y, c.target) != bit(z, c.target)


def _observe(seed, observations, backend):
    windows = sorted(observations)
    engine, seen = orbits.sample(seed, windows, backend)
    for key, value in zip(windows, seen):
        assert value == observations[key], (key, value, observations[key])
    return engine


def replay(c, m, count, *, tail="", compiled=False, diagnostic=False, backend="auto"):
    """Check all writes and literal handoffs with the physical-row runner."""
    if m < 0 or count < 0 or (compiled and c != ROOT):
        raise ValueError("invalid visit, count or compiler entry")
    seed = prepared(m) if compiled else BASE
    offset = c.load(m) if compiled else 0
    observations = {}
    rows = []

    def check(t, r, value):
        key = t-offset, t-offset+r, 1
        assert observations.setdefault(key, str(value)) == str(value)

    for _ in range(count):
        plan = rule(c)
        t, a = c.load(m), c.read(m)
        s, fire = c.target, t+plan.delay
        q = a ^ plan.sign
        z = evolve(state(t), plan.delay)
        b, other, last = (bit(z, s-i) for i in range(3))
        assert bit(z, s+1) == q & plan.gate
        assert bit(z, s+1) | bit(z, s+2) == q
        check(t, c.source, a)
        for i in range(-2, 3):
            check(fire, s+i, bit(z, s+i))
        check(fire+1, s, b ^ q)
        check(fire+1, s-1, other ^ (b | (q & plan.gate)))
        check(fire+2, s-2, last ^ (q & (other == b)))
        if diagnostic:
            compare(c, m)
        rows.append((t-offset, c.source, s, a, b, q, fire+1-offset, b ^ q))
        c, m = c.child(a), m//2
        assert c.load(m) == fire+1 and c.source == s and c.read(m) == b ^ q
    for i, v in enumerate(binary(tail), start=1):
        check(c.load(m), ray(c.level+i), int(v))
    if not observations:
        check(c.load(m), c.source, c.read(m))
    return _observe(seed, observations, backend), rows


def decode(seed, count, *, backend="auto"):
    """Follow raw addresses on the supplied row without a visit number."""
    if count < 0:
        raise ValueError("negative instruction count")
    c, t, rows = ROOT, 0, []
    for _ in range(count):
        plan = rule(c)
        fire = t+plan.delay
        sites = [(t, t+c.source, 1), (fire, fire+c.target, 1),
                 (fire+1, fire+1+c.target, 1)]
        _, values = orbits.sample(seed, sites, backend)
        a, b, result = map(int, values)
        q = a ^ plan.sign
        assert result == b ^ q
        rows.append((t, c.source, c.target, a, b, q, fire+1, result))
        c, t = c.child(a), fire+1
    return rows


def programmed(a, operands, tail="", *, backend="auto"):
    m = request(ROOT, a, operands, tail)
    engine, rows = replay(ROOT, m, len(operands), compiled=True, tail=tail,
                          diagnostic=True, backend=backend)
    assert ROOT.read(m) == a
    assert decode(prepared(m), len(operands), backend=backend) == rows
    assert "".join(str(v[4]) for v in rows) == operands
    return engine, m, rows


def switch(visits=8, *, backend="auto"):
    """Verify all sixteen tables and both timing branches without interventions."""
    if visits < 1:
        raise ValueError("expected one or more visits")
    observations = {}
    cube, modes = set(), set()
    for m in range(visits):
        t = 192+384*m
        q = bit(state(t+1), 16)
        r = bit(state(t+2), 14)
        z = bit(state(t+2), 10)
        old = bit(state(t+1), 14)
        assert q == 1-bit(state(t), 16)
        assert r == old ^ q and q+2*r == m % 4
        cube.add((q, r, z))
        for delay, site, value in ((0, 16, 1-q), (1, 16, q), (1, 15, 0),
                                   (1, 14, old), (2, 14, r), (2, 10, z)):
            observations[t+delay, t+delay+site, 1] = str(value)
        for f, delay in enumerate(DELAYS):
            sample = t+2+delay
            observations[sample, sample+10, 1] = str(z ^ (f >> (q+2*r) & 1))
        c = Stage(2, 578 if q else 194)
        assert rule(c) == Rule(2-q, 1, q) and c.load(m//2) == t+2
        fire = t+2+rule(c).delay
        first, second = (bit(state(fire), i) for i in (10, 9))
        modes.add((q, r, first))
        observations[fire, fire+9, 2] = f"{second}{first}"
        observations[fire+1, fire+10, 2] = (
            f"{second ^ (first | (q & (1-r)))}{first ^ (1-r)}")
        assert first ^ (1-r) == z ^ (1-old)
    if visits >= 8:
        assert len(cube) == len(modes) == 8
    return _observe(BASE, observations, backend), cube


def carry(f, q, r, z, operands, tail="", *, backend="auto"):
    if f not in range(16) or any(v not in (0, 1) for v in (q, r, z)):
        raise ValueError("expected one four-bit table and three bits")
    i = q + 2*r
    c = Stage(3, 194+384*i+DELAYS[f])
    a = z ^ (f >> i & 1)
    n = request(c, a, operands, tail)
    t = 192+384*(4*n+i)
    assert c.read(n) == a
    _observe(BASE, {(t+1, t+17, 1): str(q), (t+2, t+16, 1): str(r),
                    (t+2, t+12, 1): str(z)}, backend)
    engine, rows = replay(c, n, len(operands), tail=tail, backend=backend)
    assert "".join(str(v[4]) for v in rows) == operands
    return engine, t, a, rows


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("operands", nargs="?", default="10110")
    parser.add_argument("--tail", default="0")
    parser.add_argument("--address", type=int, choices=(0, 1), default=1)
    parser.add_argument("--switch", action="store_true")
    args = parser.parse_args()
    if args.switch:
        print("Switch", switch()[0], "all eight assignments, all sixteen tables")
    engine, m, rows = programmed(args.address, args.operands, args.tail)
    print(engine, "compiled root visit", m)
    print("tick  from   to  A  B  mask  write  answer")
    for t, r, s, a, b, mask, write, result in rows:
        print(f"{t:4}  {r:4} {s:4}  {a}  {b}  {mask:4}  {write:5}  {result:6}")


if __name__ == "__main__":
    main()
