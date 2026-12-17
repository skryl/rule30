"""Rule 30 remote writes and variable-length NOR tests in one physical chain.

A command like "40=1" uses a literal memory bit at a distance of 40
rays. The stored result of its exclusive OR is the next command bit.
"z100" takes the NOR of that command and all three supplied data bits.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.quad.courier import quad_courier as courier
from research.quad.delay import quad_delay as delay
from research.general.orbits.orbits import sample
from research.quad.glider.quad_glider import ACTIVE, BASE, PAD, hidden, word
from research.general.rule30.rule30 import Row


def route(phase: int, labels: str, when: int = 0) -> str:
    """Right-to-left path through the hidden 46-tick columns."""
    blocks = []
    for ch in labels:
        cols, shift = (PAD, 4) if ch == 'D' else (ACTIVE, 6)
        t = (phase + when + 23*(ch == 'B')) % 46
        blocks.append(''.join(str(x >> t & 1) for x in cols))
        phase += shift
    return ''.join(reversed(blocks))


ADAPTER = route(3, 'AAAAD') + word(1, 8)
CHANNEL = route(5, 'AADBBDDDBBDDD') + word(20, 5)
BLOCK = route(9, 'ADABBBD')
TILE = route(9, 'ADABBBD', 37)
FIELDS = tuple(route(9, plan, 37) for plan in delay.ROUTES)
RAIL = tuple(hidden.evolve(BASE, t) & 3 for t in range(46))
OUTPUT = word(0x367FB833E24, 47)
PULSE = word(0x7D57, 20)


@dataclass(frozen=True)
class Read:
    distance: int
    bit: int

    def __post_init__(self) -> None:
        if self.distance <= 0 or self.distance % 4 or self.bit not in (0, 1):
            raise ValueError('a positive multiple of four and one bit are required')

    @property
    def time(self):
        return self.distance//2 + 744

    @property
    def width(self):
        return self.distance + 999


@dataclass(frozen=True)
class Test:
    bits: str

    def __post_init__(self) -> None:
        if set(self.bits) - {'0', '1'}:
            raise ValueError('expected a binary word')

    @property
    def time(self):
        return 2088 + 1886*len(self.bits)

    @property
    def width(self):
        return 2786 + 2524*len(self.bits)


Program = tuple[Read | Test, ...]


def program(text: str) -> Program:
    def parse(token):
        if token.startswith('z'):
            return Test(token[1:])
        d, b = token.split('=')
        return Read(int(d), int(b))
    return tuple(map(parse, text.split()))


def layout(ops: Program) -> tuple[int, int, int]:
    steps = sum(g.time for g in ops)
    end = -562*((7*steps+22) % 23)
    start = end + 47 + sum(g.width for g in ops)
    return start, end, steps+1


def repeat(x: int, p: int, t: int) -> int:
    mask = (1 << t)-1
    return (x * (((1 << (p*((t+p-1)//p)))-1) // ((1 << p)-1))) & mask


def key(pairs, t: int):
    a = sum((v & 1) << i for i, v in enumerate(pairs))
    y = sum(bool(v) << i for i, v in enumerate(pairs))
    return repeat(a, len(pairs), t), repeat(y, len(pairs), t)


@lru_cache(maxsize=16384)
def road_column(offset: int, phase: int) -> int:
    return sum(int(courier.road((phase+i) % 46)[offset]) << i for i in range(46))


@lru_cache(maxsize=32)
def rewind(raw: str, cut: int, end: int, ticks: int, pairs) -> str:
    """Invert a stage column by column until the left period synchronizes.

    raw is written in increasing site order below cut at time end.
    Its continuation agrees with road(35+end) in absolute coordinates.
    """
    a, y = key(pairs, ticks)
    phase = (35+end-ticks) % 46
    period = courier.PERIOD
    future = courier.road((35+end) % 46)
    past = []

    def push(bit):
        nonlocal a, y
        b = int(bit) ^ (y.bit_count() & 1)
        past.append(str(b))
        a, y = hidden.prepend(a, y, ticks, b)

    for bit in reversed(raw):
        push(bit)
    # A complete 562-ray tile suffices to synchronize each inverse tick.
    for _ in range(562*(ticks+1)+1):
        idx = (len(past)-1-cut) % period
        u = road_column(idx, phase)
        v = road_column((idx-1) % period, phase)
        if a == repeat(u, 46, ticks) and y == repeat(u | v, 46, ticks):
            return ''.join(reversed(past))
        push(future[(idx+1) % period])
    raise AssertionError('missing track synchronization')


def clock(p: int):
    return RAIL[p:] + RAIL[:p]


@lru_cache(maxsize=32)
def lower(ops: Program) -> tuple[str, int, str]:
    """Inverse preparation under dummy ports. No command bit is needed."""
    start, cut, t = layout(ops)
    raw = ''

    def install(ticks, pairs, header):
        nonlocal raw, cut, t
        raw = rewind(raw, cut, t, ticks, pairs) + header
        cut += len(header)
        t -= ticks

    install(1, (0,), OUTPUT)
    for g in reversed(ops):
        if isinstance(g, Test):
            field = TILE + ''.join(FIELDS[int(b)] for b in g.bits)
            install(g.time-1, clock(42), field + CHANNEL)
            install(1, (1,), '10')
        else:
            install(737, clock(12), ADAPTER)
            install(7, (3, 0, 3, 0, 3, 2, 1), word(7, 8))
            install(g.distance//2, (2, 1), '01'+str(g.bit)+'0'*(g.distance-1))
    assert t == 0 and cut == start
    first = cut-len(raw)
    index = -first % courier.PERIOD
    base = courier.road(35)
    return raw, first, base[index:]+base[:index]


def initial(ops: Program, q: int) -> Row:
    if q not in (0, 1):
        raise ValueError('expected one command bit')
    low, first, left = lower(ops)
    return Row(low + word(0x7D56 | q, 20), first, left, '0')


def expected(ops: Program, q: int, copies: int, replace: int | None):
    """Point checks on the ordinary orbit or on a separate diagnostic."""
    j, end, delay_ticks = layout(ops)
    t = 0
    checks = []
    flip = None

    def check(stamp, ray, bits):
        checks.append((stamp, stamp+ray, bits))

    for i, g in enumerate(ops):
        check(t, j, PULSE if q else word(2, 2))
        if not q:
            check(t+1, j, word(1, 2))
        k = j-g.width
        if isinstance(g, Read):
            a = j-g.distance
            check(t, a-2, '01'+str(g.bit)+'0'*(g.distance-1))
            h = t+g.distance//2
            check(h-1, a, str(g.bit))
            q ^= g.bit
            check(h, a-10, word(0xA07+1024*q, 12))
            if i == replace:
                flip = (h, h+a)
                q ^= 1
            check(h+7, k, ADAPTER + word(6+q, 3))
        else:
            check(t, j-2, '10')
            field = TILE + ''.join(FIELDS[int(b)] for b in g.bits)
            check(t+1, k, field+CHANNEL+str(1-q)+'1')
            if i == replace:
                if not q:
                    raise ValueError('only the slow launch has a proved redirection')
                flip = (t+1, t+1+j-2)
                q = 0
            u = t+1160+46*q
            edge = j-1550
            for b in reversed(g.bits):
                edge -= delay.WIDTH
                check(u, edge, delay.RECORDS[int(b)]+delay.MARK)
                u += 1886+46*int(b)
            check(u, k, BLOCK+delay.MARK)
            check(u+928, k, PULSE)
            assert u+928 == t+g.time+46*(q+g.bits.count('1'))
            q = int(u+928 == t+g.time)
        j = k
        t += g.time
    assert j == end+47 and t+1 == delay_ticks
    check(t, end, OUTPUT+str(q))
    for i in range(copies+1):
        t = delay_ticks+424*i
        j = end-562*i
        check(t, j-562, courier.tile(0)+word(courier.marker(q), 46))
        check(t+32, j-1, str(1-q))
        check(t+33, j-3, str(1-q))
    if replace is not None and flip is None:
        raise ValueError('no such instruction')
    return sorted(checks), flip, q


def replay(ops: Program, q: int, copies: int = 2, backend: str = 'auto',
           replace: int | None = None) -> tuple[str, int]:
    checks, flip, answer = expected(ops, q, copies, replace)
    row = initial(ops, q)
    name, values = sample(row, [(t, i, len(bits)) for t, i, bits in checks],
                          backend, flip=flip)
    for (t, i, bits), got in zip(checks, values, strict=True):
        if got != bits:
            raise AssertionError((t, i, bits[:64], got[:64]))
    return name, answer


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('code', nargs='?', default='400=1 z000 1200=1')
    parser.add_argument('--q', type=int, choices=(0, 1), default=0)
    parser.add_argument('--copies', type=int, default=2)
    parser.add_argument('--backend', default='auto')
    parser.add_argument('--replace', type=int, help='flip one write, indexed from zero')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        for q, b, c, toggle in product(range(2), repeat=4):
            ops = (Read(400, b), Test('0'+str(c)), Read(1200, 1))
            name, out = replay(ops, q, backend=args.backend, replace=0 if toggle else None)
            assert out == ((q ^ b ^ toggle) | c)
        print(f'Passed eight ordinary programs and eight diagnostics using {name}.')
        return
    ops = program(args.code)
    _, _, t = layout(ops)
    name, out = replay(ops, args.q, args.copies, args.backend, args.replace)
    mode = 'diagnostic' if args.replace is not None else 'unedited'
    print(f'{mode} orbit using {name}, output {out} at tick {t}')


if __name__ == '__main__':
    main()
