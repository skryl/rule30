"""An autonomous first-free allocation, followed by a physical countdown.

All observations in replay() come from one unedited Rule 30 light cone.
diagnose() instead compares a second cone with a single changed cell.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import cone, sample
from research.quad.hidden.quad_hidden import WORDS, evolve
from research.general.rule30.rule30 import Row

PERIOD = 46
SOURCE = 33


def low(n: int) -> int:
    if n < 1:
        raise ValueError('positive integer required')
    return (n & -n).bit_length()-1


def free(slots: int) -> int:
    return low(slots+1)


def price(slots: int) -> int:
    return sum(i for i in range(slots.bit_length()) if slots >> i & 1)


@dataclass(frozen=True)
class State:
    u: int
    v: int
    slots: int

    @property
    def gap(self) -> int:
        return self.u-self.v

    @property
    def phase(self) -> int:
        return self.slots+1-(1 << self.gap)

    @property
    def ticks(self) -> int:
        return PERIOD << max(0, self.gap-1)

    @property
    def offset(self) -> int:
        return self.u-price(self.slots)

    @property
    def tag(self) -> int:
        return 2*abs(self.offset)+int(self.offset < 0)

    def advance(self) -> State:
        if self.gap:
            return State(self.u, self.v+1, self.slots)
        j = free(self.slots)
        return State(self.u+j, self.v, self.slots | (1 << j))


def start(u: int, v: int, payload: int = 0) -> State:
    if not 0 <= v <= u or payload < 0:
        raise ValueError('require 0 <= V <= U and a nonnegative payload')
    return State(u, v, ((payload+1) << (u-v+1))-1)


def base(tag: int) -> Row:
    """Rays below 33 are blank. The first hidden block starts at zero."""
    upper = WORDS[1][SOURCE:]+WORDS[0]*(tag+2)+WORDS[1]
    return Row(upper, SOURCE, '0', WORDS[0])


@lru_cache(maxsize=6)
def seed(u: int, v: int, payload: int = 0, backend: str = 'auto') -> Row:
    state = start(u, v, payload)
    data = base(state.tag)
    ticks = PERIOD*state.phase
    lo = SOURCE-2*ticks
    hi = SOURCE+len(data.data)
    _, (bits,) = sample(data, [(ticks, lo+ticks, hi-lo)], backend)
    return Row(bits, lo, '0', WORDS[0])


def decode(row: Row) -> State:
    """Read one sufficiently large window, without a tick or initial state."""
    def mark(hi):
        for i in range(hi, 32, -1):
            if row[i] != row[i+372]:
                return i
        raise ValueError('missing hidden mark')

    last = mark(row.start+len(row.data))
    first = mark(last-1116)
    tag, rem = divmod(last-first, 372)
    tag -= 3
    left = row.data.find('1')
    if tag < 0 or rem or first < 328 or left < 0:
        raise ValueError('invalid hidden bank')
    phase, rem = divmod(first-328+SOURCE-row.start-left, 2*PERIOD)
    if rem or phase <= 0:
        raise ValueError('invalid edge spacing')
    d = low(phase)
    slots = phase+(1 << d)-1
    u = price(slots)+(-1 if tag % 2 else 1)*(tag//2)
    if u < d:
        raise ValueError('invalid charge')
    return State(u, u-d, slots)


@lru_cache(maxsize=64)
def distance(i: int) -> int:
    """Reference tap on an exact clipped strip in the moving frame."""
    if i < 0:
        raise ValueError('negative slot')
    drive = int(WORDS[1][SOURCE:SOURCE+2*PERIOD][::-1], 2)
    width = max(16, i+1)
    while True:
        x = 0
        mask = (1 << width)-1
        for _ in range(1 << i):
            x = evolve(drive << width | x, PERIOD) & mask
        if x:
            return width+1-x.bit_length()
        width *= 2


def _gate(phase: int) -> tuple[int, int, int, int]:
    z = phase % 2
    a = int(phase % 4 >= 2)
    return z, a, z ^ a, int(2 <= phase % 8 <= 5)


def _check(row, events, backend, flip=None):
    events.sort(key=lambda e: e[0])
    name, values = sample(row, [e[:3] for e in events], backend, flip=flip)
    for (t, j, _, expected), bits in zip(events, values, strict=True):
        if isinstance(expected, State):
            obs = Row(bits, j, '0', WORDS[0])
            got = decode(obs)
            if got != expected:
                raise AssertionError((t, expected, got))
            if cone(obs, t+SOURCE, t+372*(expected.tag+4)) != base(expected.tag).data:
                raise AssertionError((t, 'hidden bank'))
        elif expected != bits:
            raise AssertionError((t, j, expected, bits))
    return name


def _contact(events, t: int, index: int):
    """Check the actual pair at every tick and the write to each reached tap."""
    d = distance(index)
    for i in range(d//2):
        events.append((t+i, t+SOURCE-i-1, 2, '01'))
    if d % 2:
        events.append((t+d//2, t+SOURCE-d//2-1, 2, '11'))
    else:
        events.append((t+d//2, t+SOURCE-d//2, 1, '0'))
    for i in range(index+1):
        k = distance(i)
        a = t+(k+1)//2
        events.append((t, t+SOURCE-k, 1, str(int(i == index))))
        events.append((a, a+SOURCE-k, 1, str(int(i != index))))


def replay(u: int, v: int, payload: int = 0, steps: int = 10,
           backend: str = 'auto') -> tuple[str, list[State]]:
    if steps < 0:
        raise ValueError('negative step count')
    row = seed(u, v, payload, backend)
    state = start(u, v, payload)
    t, trace, events = 0, [], []
    for _ in range(steps+1):
        trace.append(state)
        lo = t+SOURCE-2*PERIOD*state.phase-1
        hi = t+372*(state.tag+4)
        events.append((t, lo, hi-lo, state))
        _contact(events, t, state.gap)
        z, a, b, c = _gate(state.phase)
        if z != int(state.u == state.v):
            raise AssertionError('inconsistent zero test')
        events.append((t, t+24, 4, f'{c}{a}{b}{z}'))
        a1, b1, c1 = a ^ z, b ^ (1-z), c ^ (b & z)
        d = t+PERIOD
        events.append((d, d+24, 4, f'{c1}{a1}{b1}{1-z}'))
        if z:
            j = free(state.slots)
            if a1 != int(j == 1):
                raise AssertionError('wrong first allocation bit')
            _contact(events, d, j)
            events.append((d+PERIOD, d+PERIOD+24, 1, str(c1)))
        t += state.ticks
        state = state.advance()
    return _check(row, events, backend), trace


def diagnose(u: int, payload: int = 0, edit: str = 'slot', backend: str = 'auto'):
    """Compare with an intervention at the flag, the scratch write or the allocation."""
    row = seed(u, u, payload, backend)
    state = start(u, u, payload)
    j = free(state.slots)
    k = free(state.slots | (1 << j))
    ordinary, altered = [], []
    z, a, b, c = _gate(state.phase)
    if edit == 'slot':
        t = PERIOD+(distance(j)+1)//2
        site = t+SOURCE-distance(j)
        t1 = PERIOD*((1 << j)+1)
        _contact(ordinary, t1, k)
        _contact(altered, t1, j)
        bit = 0
    elif edit == 'flag':
        t, site, bit = 0, 27, z
        ordinary.append((PERIOD, PERIOD+25, 2, f'{1-a}{b}'))
        altered.append((PERIOD, PERIOD+25, 2, f'{a}{1-b}'))
    elif edit == 'scratch':
        t, site, bit = PERIOD, PERIOD+25, 1-a
        ordinary.append((2*PERIOD, 2*PERIOD+24, 1, str(c ^ b)))
        altered.append((2*PERIOD, 2*PERIOD+24, 1, str(1 ^ c ^ b)))
    else:
        raise ValueError('use slot, flag or scratch')
    for events in (ordinary, altered):
        events.append((t, site, 1, str(bit)))
    name = _check(row, ordinary, backend)
    _check(row, altered, backend, (t, site))
    return name, (t, site)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('u', type=int)
    parser.add_argument('v', type=int)
    parser.add_argument('--payload', type=lambda s: int(s, 0), default=0)
    parser.add_argument('--steps', type=int, default=10)
    parser.add_argument('--backend', default='auto')
    args = parser.parse_args()
    engine, visits = replay(args.u, args.v, args.payload, args.steps, args.backend)
    print(engine)
    print(' tick   U   V  gap   occupied     operation')
    t = 0
    for s in visits:
        op = 'count' if s.gap else f'allocate {free(s.slots)}'
        print(f'{t:5} {s.u:3} {s.v:3} {s.gap:4}   {s.slots:8b}     {op}')
        t += s.ticks
