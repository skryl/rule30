"""An autonomous Rule 30 scan with separate command and target records.

A string of triples pdu programs two operations per block, the first
on (p,d) and the second on (u,1-d). The first target chooses where
and when the second command arrives. Construction uses the temporal
columns from quad_glider. Replay samples ordinary Rule 30 light cones.
"""

from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import product

from research.general.orbits.orbits import sample
from research.quad.glider.quad_glider import ACTIVE, PAD, gate, hidden, word
from research.general.rule30.rule30 import Row, binary

FIRST = 391
STRIDE = 765
WIDTH = 1020
LEAD = 255
TOKEN = word(0x4A37C8, 23)

# The letter paths are in encounter order (right to left).
COMMAND = (('DA', (12, 185)), ('AD', (178, 19)))
TARGET = (('DDA', (12, 9, 172)), ('A', (178,)))
SPAN = (523, 497)
TICKS = (390, 375)
PHASE = (24, 39)


def path(start: int, phase: int, plan: str, times: tuple[int, ...]) -> str:
    """Build a spatial word by undoing the arrival delay of each part."""
    pieces = []
    elapsed = 0
    key = start
    for letter, delay in zip(plan, times, strict=True):
        columns, shift = (PAD, 4) if letter == 'D' else (ACTIVE, 6)
        t = (key + phase - elapsed) % 46
        pieces.append(''.join(str(v >> t & 1) for v in columns))
        key = (key + shift + delay) % 23
        elapsed += delay
    return ''.join(reversed(pieces))


@lru_cache(None)
def stage(p: int, d: int, phase: int) -> str:
    c, a = COMMAND[p]
    t, b = TARGET[d]
    return path(3, phase, c+t, a+b)


def block(job: str, phase: int) -> str:
    p, d, u = map(int, job)
    return stage(u, 1-d, (phase+PHASE[d]) % 46) + stage(p, d, phase % 46)


def initial(program: str, a: int, b: int, higher: str = '') -> Row:
    """Triples and higher bits are ordered outwards from the trigger."""
    if len(binary(program)) % 3:
        raise ValueError('expected complete three-bit records')
    n = len(program)//3
    records = ''.join(block(program[3*i:3*i+3], 23+63*i) for i in reversed(range(n)))
    left = ''.join(block('000', 23+63*i)[::-1] for i in range(n, n+46))
    head = path(19, 20, 'DA', (9, 172))
    upper = ''.join(hidden.WORDS[int(v)] for v in binary(higher))
    return Row(records+head+gate(a, b)+upper, -LEAD-WIDTH*n, left, hidden.WORDS[0])


def job_at(program: str, i: int) -> str:
    return program[3*i:3*i+3] or '000'


def observations(program: str, a: int, b: int, visits: int):
    """Values at physical sites. Holds and boundary checks include whole words."""
    q = a & b
    yield 0, 19, str(a)
    yield 0, 270, str(b)
    for i in range(visits):
        tick = FIRST + STRIDE*i
        edge = -LEAD - WIDTH*i
        p, d, u = map(int, job_at(program, i))
        for c, x in ((p, d), (u, 1-d)):
            w = c ^ q
            v = 1 - (c & q)
            out = x ^ (q & (1-c))
            yield tick, tick+edge-SPAN[x], stage(c, x, 0)
            if q:
                yield tick, tick+edge, TOKEN
            for t in (1, 100, 197):
                yield tick+t, tick+t+edge-SPAN[x], stage(0, x, t % 46)[:-LEAD]
            for delay, offset, value in [
                (1, -1, w),
                (2, -3, w),
                (5, -2, c & q),
                (199, -248, w),
                (200, -250, 1-w),
                (201, -252, v),
                (203, -254, v),
                (204, -256, out),
                (205, -258, 1 - (x | out)),
            ]:
                yield tick+delay, tick+delay+edge+offset, str(value)
            tick += TICKS[x]
            edge -= SPAN[x]
        for s in (0, 201, 390, 765):
            t = FIRST + STRIDE*i+s
            yield t, t+edge-WIDTH, block(job_at(program, i+1), 63+s)


def replay(program: str, a: int, b: int, visits: int, higher: str = '',
           backend: str = 'auto') -> tuple[str, str]:
    x = initial(program, a, b, higher)
    expected = sorted(observations(program, a, b, visits))
    method, values = sample(x, [(t, j, len(bits)) for t, j, bits in expected], backend)
    at = {}
    for (t, j, bits), value in zip(expected, values, strict=True):
        if bits != value:
            raise AssertionError((program, a, b, t, j, bits, value))
        at[t, j] = value
    writes = []
    for i in range(visits):
        d = int(job_at(program, i)[1])
        writes.append(at[595+STRIDE*i, 84-255*i])
        writes.append(at[(970 if d else 985)+STRIDE*i, (-38 if d else -49)-255*i])
    return method, ''.join(writes)


def check(backend: str = 'auto') -> None:
    cases = 0
    triples = [''.join(p) for p in product('01', repeat=3)]
    for a, b in product((0, 1), repeat=2):
        for program in ['', *triples, ''.join(triples), '011101100'*8]:
            method, _ = replay(program, a, b, len(program)//3+2, '1101001', backend)
            cases += 1
    print(f'Passed {cases} autonomous orbits using {method}.')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('program', nargs='?', default='100011101000')
    parser.add_argument('--inputs', choices=('00', '01', '10', '11'), default='11')
    parser.add_argument('--visits', type=int)
    parser.add_argument('--higher', default='')
    parser.add_argument('--backend', default='auto')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        check(args.backend)
        return
    visits = len(args.program)//3 if args.visits is None else args.visits
    if visits < 1:
        parser.error('at least one visit is required')
    a, b = map(int, args.inputs)
    method, writes = replay(args.program, a, b, visits, args.higher, args.backend)
    print(f'{method}, {2*visits} writes')
    print('block  pdu   first   second   second tick   second site')
    for i in range(visits):
        job = job_at(args.program, i)
        d = int(job[1])
        t = (970 if d else 985) + STRIDE*i
        j = (-38 if d else -49) - 255*i
        print(f'{i:5}  {job}   {writes[2*i]:>5}   {writes[2*i+1]:>6}   {t:11}   {j:11}')


if __name__ == '__main__':
    main()
