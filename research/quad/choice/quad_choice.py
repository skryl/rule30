"""Replay address selection, two-cell writes and signed timing in Rule 30.

Each routing instruction is a pair of output bits indexed by the previous
answer. The repeating tail executes negation, identity, negation. The native
runner evolves one light cone, optionally with one diagnostic bit flip.
"""

from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import product

from research.general.orbits.orbits import sample
from research.quad.rhythm.quad_rhythm import route
from research.quad.table.quad_table import MARK, PATH, RECORD, TIME, WIDTH, table
from research.general.rule30.rule30 import Row

PATHS = {'00': 'AAADABDDADADBDBDBA', '01': PATH[0],
         '10': PATH[1], '11': 'BDDADDAADBDAAABDAA'}
SEND = 'AADADAADDDADBBBDBDBADBDAA'
STRIDE, TICKS, START = 9266, 7088, 6513
Program = tuple[str, ...]


@lru_cache(maxsize=46)
def transfer(phase: int) -> str:
    return route(3, SEND, phase)


@lru_cache(maxsize=184)
def station(pair: str, phase: int) -> str:
    if pair not in PATHS:
        raise ValueError('instructions are 00, 01, 10 or 11')
    return (transfer((phase+4) % 46) + route(3, PATHS['10'], phase+2)
            + route(3, PATHS[pair], phase))


def command(program: Program, i: int) -> str:
    return program[i] if i < len(program) else ('10', '01', '10')[i % 3]


@lru_cache(maxsize=1)
def background() -> str:
    return ''.join(station(command((), i), (40+42*i) % 46)[::-1] for i in range(69))


def initial(program: Program, q: int, pair: str) -> Row:
    if q not in (0, 1):
        raise ValueError('the initial address is a bit')
    data = ''.join(station(program[i], (40+42*i) % 46)
                   for i in reversed(range(len(program))))
    data += transfer(2) + table(pair) + MARK[q].ljust(42, '0')
    left = background()
    n = len(program) % 69 * STRIDE
    return Row(data, -START-len(program)*STRIDE, left[n:]+left[:n], '0')


def expected(program: Program, q: int, pair: str, steps: int,
             edit: tuple[int, str] | None = None):
    """Generate physical windows. Samples precede the optional intervention."""
    if steps < 0:
        raise ValueError('negative number of stations')
    checks, launches = [], []
    flip = None

    def check(t, j, bits):
        checks.append((t, t+j, str(bits)))

    def written(t, k, c, d):
        check(t, k-41, c)
        check(t, k-29, d)

    def inspect(t, k, active, p, undo=False):
        written(t, k, 1, 0)
        check(t+3, k-3, 1-active)
        check(t+10, k-3, active)
        written(t+34, k, p if active else 1, p if active else 0)
        check(t+35, k-(42, 30)[p], 0 if undo else active)
        if not undo:
            written(t+41, k, 1, 0)

    check(0, -WIDTH, table(pair)+MARK[q])
    v = int(pair[q])
    check(TIME, -START, transfer(0)+MARK[v])
    q, base = 1-v, 4974+46*v
    count = 0
    for i in range(steps+1):
        ray = -START-STRIDE*i
        nominal = base+TICKS*i
        t = nominal+46*count
        d = command(program, i)
        launches.append((t, q))
        if i == steps:
            check(t, ray-STRIDE, station(d, 0)+MARK[q])
            break
        p = int(d[q])
        k = ray-WIDTH
        tag = edit[1] if edit and edit[0] == i else None
        if tag in ('early0', 'early1'):
            if not count:
                raise ValueError('an early release requires a positive countdown')
            p, count = int(tag[-1]), 0
            u = nominal+TIME
            check(u, k-WIDTH, RECORD)
            written(u, k, 1, 0)
            f = u+(3, 10)[p]
            check(f, k-3, 1-p)
            flip = f, f+k-3
            written(u+34, k, p, p)
            v = 1-p
        else:
            check(t, ray-STRIDE, station(d, 0)+MARK[q])
            for m in range(count):
                inspect(nominal+TIME+46*m, k, 0, p)
            u = t+TIME
            check(u, k-WIDTH, RECORD+MARK[p])
            v = 1-p
            if tag in ('a', 'b'):
                index = int(tag == 'b')
                flip = u, u+k-(65, 18)[index]
                v ^= int(index == p)
            else:
                inspect(u, k, 1, p, tag == 'undo')
                if tag == 'undo':
                    flip = u+34, u+34+k-(41, 29)[p]
                    v ^= 1
        check(u+TIME, ray-STRIDE, transfer(0)+MARK[v])
        if tag == 'write':
            flip = u+TIME, u+TIME+k-2748
            v ^= 1
        count += v
        q = 1-v
    if edit is not None and flip is None:
        raise ValueError('no matching intervention')
    return sorted(checks), flip, launches


def replay(program: Program, q: int, pair: str, steps: int = 6,
           backend: str = 'auto', edit: tuple[int, str] | None = None):
    row = initial(program, q, pair)
    checks, flip, launches = expected(program, q, pair, steps, edit)
    name, values = sample(row, [(t, j, len(s)) for t, j, s in checks],
                          backend, flip=flip)
    for (t, j, want), got in zip(checks, values, strict=True):
        if want != got:
            i = next(i for i in range(len(got)) if want[i] != got[i])
            raise AssertionError((t, j+i, want[i], got[i]))
    return name, launches


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('program', nargs='*', help='routing pairs before the fixed tail')
    parser.add_argument('--q', type=int, choices=(0, 1), default=0)
    parser.add_argument('--pair', default='10')
    parser.add_argument('--steps', type=int, default=6)
    parser.add_argument('--backend', default='auto')
    parser.add_argument('--flip', nargs=2, metavar=('INDEX', 'a|b|write|undo|early0|early1'),
                        help='diagnostic only, zero-based station index')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        for a, b, q in product('01', repeat=3):
            name, seq = replay((), int(q), a+b, 6, args.backend)
            v = int((a+b)[int(q)])
            assert seq[6] == (4974+46*v+2*(21356-46*v), 1-v)
        for p in (0, 1):
            for tag in ('a', 'b', 'write', 'undo', 'early0', 'early1'):
                name, seq = replay(('00', '11', '01', '10'), p, '10', 5, args.backend, (2, tag))
        print(f'Passed eight ordinary and twelve diagnostic orbits using {name}.')
        return
    edit = (int(args.flip[0]), args.flip[1]) if args.flip else None
    name, launches = replay(tuple(args.program), args.q, args.pair,
                            args.steps, args.backend, edit)
    kind = 'diagnostic' if edit else 'unedited'
    print(f'{kind} orbit using {name}')
    print('station    tick    command')
    for i, (tick, q) in enumerate(launches):
        print(f'{i:7} {tick:7} {q:10}')


if __name__ == '__main__':
    main()
