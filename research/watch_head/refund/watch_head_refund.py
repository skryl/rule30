"""A first-free allocation with refunds on a fixed 46-tick clock.

The physical probe reads each released slot again. The optional diagnostic
checks the effect of changing just that release on a second light cone.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row
from research.watch_head.slots import watch_head_slots as slots

P = slots.PERIOD


def fee(i: int) -> int:
    return 0 if i == 0 else 1 << max(0, i-2)


@dataclass(frozen=True)
class State:
    u: int
    v: int
    bitmap: int
    level: int

    @property
    def tag(self) -> int:
        difference = self.u-(self.bitmap+1)//4
        return 4*abs(difference)+2*int(difference < 0)

    @property
    def phase(self) -> int:
        return self.bitmap+1-(1 << self.level)

    def advance(self) -> State:
        if self.u == self.v:
            j = slots.free(self.bitmap)
            return State(self.u+fee(j), self.v, self.bitmap | (1 << j), j)
        if self.level == 1:
            return State(self.u, self.v+1, self.bitmap, 0)
        keep = self.bitmap & ~((1 << self.level)-1)
        return State(self.v, self.v, keep | 1, 0)


def start(b: int, d: int, h: int) -> State:
    if min(b, d, h) < 0:
        raise ValueError('negative amount, fee index or payload')
    return State(b+fee(d), b, ((h+1) << (d+1))-1, d)


@lru_cache(maxsize=6)
def seed(b: int, d: int = 0, h: int = 0, backend: str = 'auto') -> Row:
    s = start(b, d, h)
    raw = slots.base(s.tag)
    t = P*s.phase
    lo = slots.SOURCE-2*t
    hi = raw.start+len(raw.data)
    _, (bits,) = sample(raw, [(t, lo+t, hi-lo)], backend)
    return Row(bits, lo, '0', raw.right)


def decode(row: Row) -> State:
    """Decode a single bounded window independently of phase and input."""
    x = slots.decode(row)
    if x.tag % 2:
        raise ValueError('odd refund tag')
    origin = x.tag//2
    u = (x.slots+1)//4+(-1 if origin % 2 else 1)*(origin//2)
    if u < fee(x.gap):
        raise ValueError('invalid charge')
    return State(u, u-fee(x.gap), x.slots, x.gap)


def replay(b: int, d: int = 0, h: int = 0, steps: int = 12,
           backend: str = 'auto') -> tuple[str, list[State]]:
    if steps < 0:
        raise ValueError('negative step count')
    row = seed(b, d, h, backend)
    s = start(b, d, h)
    trace, events = [], []
    for k in range(steps+1):
        t = P*k
        trace.append(s)
        lo = row.start-t-1
        hi = row.start+len(row.data)+t
        events.append((t, lo, hi-lo, s))
        z = int(s.u == s.v)
        a = int(slots.free(s.bitmap) > 1) if z else int(s.level == 1)
        c = int(2 <= s.phase % 8 <= 5)
        events.append((t, t+24, 4, f'{c}{a}{a^z}{z}'))
        slots._contact(events, t, s.level)
        s = s.advance()
    events.sort(key=lambda e: e[0])
    name, windows = sample(row, [e[:3] for e in events], backend)
    for (t, j, _, expected), bits in zip(events, windows, strict=True):
        if isinstance(expected, State):
            obs = Row(bits, j, row.left, row.right)
            got = decode(obs)
            if got != expected:
                raise AssertionError((t, expected, got))
            if cone(obs, t+slots.SOURCE, t+372*(got.tag+4)) != slots.base(got.tag).data:
                raise AssertionError((t, 'hidden bank'))
        elif bits != expected:
            raise AssertionError((t, j, expected, bits))
    return name, trace


def diagnose(b: int, h: int, i: int = 1, backend: str = 'auto'):
    """Change the literal release of i. At its next read the scan now proceeds."""
    s = start(b, 0, h)
    j = slots.free(s.bitmap)
    if not 0 < i < j:
        raise ValueError('choose a slot released by the first allocation')
    row = seed(b, 0, h, backend)
    d = slots.distance(i)
    written = P+(d+1)//2
    site = written+slots.SOURCE-d
    launch = P+(P << i)
    ordinary = [(written, site, 1, '1')]
    altered = [(written, site, 1, '1')]
    slots._contact(ordinary, launch, i)
    altered.append((launch, launch+slots.SOURCE-d, d, '0'*d))
    for k in range(d//2):
        altered.append((launch+k, launch+slots.SOURCE-k-1, 2, '01'))
    if d % 2:
        altered.append((launch+d//2, launch+slots.SOURCE-d//2-1, 2, '01'))
    else:
        altered.append((launch+d//2, launch+slots.SOURCE-d//2, 1, '1'))
    if i == 1:
        c = int(j == 2)
        ordinary.append((138, 138+24, 4, f'{1-c}110'))
        altered.append((138, 138+24, 4, f'{c}000'))
        altered.append((142, 142+24, 2, f'{c}1'))
    name = slots._check(row, ordinary, backend)
    slots._check(row, altered, backend, (written, site))
    return name, (written, site), launch+d//2


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('base', type=int)
    parser.add_argument('--level', type=int, default=0)
    parser.add_argument('--payload', type=lambda s: int(s, 0), default=0)
    parser.add_argument('--steps', type=int, default=12)
    parser.add_argument('--backend', default='auto')
    args = parser.parse_args()
    engine, visits = replay(args.base, args.level, args.payload, args.steps, args.backend)
    print(engine)
    print(' tick   U   V    slots  Z A  operation')
    for k, s in enumerate(visits):
        z, a = slots._gate(s.phase)[:2]
        op = (f'allocate {slots.free(s.bitmap)}' if z else 'count' if a
              else f'refund and free 1..{s.level-1}')
        print(f'{P*k:5} {s.u:3} {s.v:3} {s.bitmap:8b}  {z} {a}  {op}')
