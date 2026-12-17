"""Two amounts on one ordinary Rule 30 orbit, with a recurring equality test.

Each snapshot is decoded independently. Optional single-cell changes are
dependency checks and are absent from the ordinary run.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.quad.tally import quad_tally as tally
from research.general.orbits.orbits import cone, sample
from research.quad.hidden.quad_hidden import WORDS, evolve
from research.general.rule30.rule30 import Row

Program = tuple[str, ...]
WIDTH = 5048
WAIT = 46
PASS = 3818


@dataclass(frozen=True)
class State:
    u: int
    v: int
    r: int

    @property
    def time(self) -> int:
        return PASS*self.r+WAIT*self.v

    @property
    def edge(self) -> int:
        return self.time-38-WIDTH*self.r

    @property
    def gap(self) -> int:
        return self.u-self.v


def fill(i: int) -> str:
    return '00' if i % 2 else '01'


def station(pair: str) -> str:
    if pair not in ('00', '01', '10', '11'):
        raise ValueError('each command needs two bits')
    return tally.card('gain')+tally.card(pair)


LEFT = station('01')[::-1]+station('00')[::-1]


def raw(u: int, program: Program) -> Row:
    if u < 0:
        raise ValueError('negative U')
    deck = ('10',)*u+program
    if len(deck) % 2:
        deck += (fill(len(deck)),)
    low = ''.join(station(pair) for pair in reversed(deck))
    high = WORDS[1]+WORDS[0]*(u+2)+WORDS[1]
    return Row(low+tally.MARK[0]+high, -38-len(low), LEFT, WORDS[0])


@lru_cache(maxsize=6)
def seed(u: int, v: int, program: Program = ()) -> Row:
    """Prepare the finite input by a linear number of ordinary ticks."""
    if not 0 <= v <= u:
        raise ValueError('require 0 <= V <= U')
    row = raw(u, program)
    t = State(u, v, u).time
    n = len(row.data)
    x = int(cone(row, row.start, row.start+n+2*t)[::-1], 2)
    x = evolve(x, t) & ((1 << n)-1)
    return Row(f'{x:0{n}b}'[::-1], row.start+t, LEFT, WORDS[0])


def _delay(row: Row, j: int, bound: int) -> int | None:
    """First low bit on the seam at phases 0,46,...,46*bound."""
    x = int(cone(row, j, j+1+2*WAIT*bound)[::-1], 2)
    for i in range(bound+1):
        if not x & 1:
            return i
        x = evolve(x, WAIT)
    return None


def decode(row: Row) -> State:
    """Use a single row, without the initial amounts, program or tick."""
    end = row.start+len(row.data)

    def last(hi):
        for j in range(hi, -1, -1):
            if row[j] != row[j+372]:
                return j
        raise ValueError('missing mark')

    high = last(end)
    low = last(high-1116)
    u = (high-low)//372-3
    t = low-328
    if t < PASS*u or u < 0 or t % WAIT or (high-low) % 372:
        raise ValueError('invalid mark positions')
    r = t//PASS
    while r > u and _delay(row, t-37-WIDTH*r, 2) is None:
        r -= 1
    d = _delay(row, t-37-WIDTH*r, u+2)
    if d is None:
        raise ValueError('missing arrival')
    v = (t-PASS*r)//WAIT
    return State(v+d, v, r)


def replay(u: int, v: int, program: Program = (), steps: int = 8,
           backend: str = 'auto', flip: tuple[int, str] | None = None):
    """Check every decoded state, local test, scratch pair and gain on one orbit."""
    if steps < 0:
        raise ValueError('negative step count')
    row = seed(u, v, program)
    s = State(u, v, u)
    t0 = s.time
    edit = None
    trace, events = [], []

    def command(r):
        return program[r-u] if r-u < len(program) else fill(r)

    for i in range(steps+1):
        tag = flip[1] if flip is not None and flip[0] == i else None
        t, k = s.time-t0, s.edge
        pair = command(s.r)
        lo = min(k-WIDTH*max(1, u+len(program)-s.r),
                 s.time-38-WIDTH*(s.time//PASS+1))
        hi = s.time+372*(u+4)
        events.append((t, lo, hi-lo, s))
        trace.append(s)

        def check(delta, offset, bits):
            bits = str(bits)
            events.append((t+delta, k+delta+offset, len(bits), bits))

        z = int(s.gap == 0)
        check(0, -17, 0)
        check(0, -9, 0)
        check(2, -3, f'{z}1')
        if i == steps:
            break
        if tag == 'bypass':
            if z:
                raise ValueError('bypass needs a positive difference')
            edit = t+2, k-1
            z = 1
        check(20, -17, z)
        check(20, -9, 1-z)
        check(21, -17, 0)
        check(21, -9, 0)
        if tag != 'bypass':
            check(21, -11, z)
        if z:
            q = int(pair == '00')
            if tag != 'bypass':
                check(1035, -1380, 1-int(pair[1]))
            if tag == 'boost' and pair == '01':
                edit = t+1035, k+1035-1380
                q = 1
            check(1102, -1412, q)
            gain = 1932+23*q
            check(gain, -2524, tally.MARK[q])
            check(gain, -2581, q)
            if tag == 'suppress' and pair == '00':
                edit = t+gain, k+gain-2581
                q = 0
            s = State(s.v+1+q, s.v, s.r+1)
        else:
            s = State(s.u, s.v+1, s.r)
    if flip is not None and edit is None:
        raise ValueError('invalid intervention or index')

    events.sort(key=lambda e: e[0])
    name, windows = sample(row, [e[:3] for e in events], backend, flip=edit)
    for (t, j, _, expected), bits in zip(events, windows, strict=True):
        if isinstance(expected, State):
            observed = Row(bits, j, LEFT, WORDS[0])
            got = decode(observed)
            if got != expected:
                raise AssertionError((t, expected, got))
            k = got.edge
            if cone(observed, got.time, got.time+372*(u+4)) != (
                    WORDS[1]+WORDS[0]*(u+2)+WORDS[1]):
                raise AssertionError((t, 'high bank'))
            for r in range(got.r, max(got.r+1, u+len(program))):
                end = k-WIDTH*(r-got.r)
                if cone(observed, end-WIDTH, end) != station(command(r)):
                    raise AssertionError((t, 'waiting station', r))
            if (cone(observed, k, k+38) == tally.MARK[0]) != (got.gap == 0):
                raise AssertionError((t, 'marker', got))
        elif bits != expected:
            raise AssertionError((t, j, expected, bits))
    return name, trace


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('u', type=int)
    parser.add_argument('v', type=int)
    parser.add_argument('commands', nargs='*')
    parser.add_argument('--steps', type=int, default=8)
    parser.add_argument('--backend', default='auto')
    args = parser.parse_args()
    engine, states = replay(args.u, args.v, tuple(args.commands), args.steps, args.backend)
    print(engine)
    print(' tick     U     V   station  equal')
    for state in states:
        print(f'{state.time-states[0].time:5} {state.u:5} {state.v:5} {state.r:6}'
              f'       {int(state.gap == 0)}')
