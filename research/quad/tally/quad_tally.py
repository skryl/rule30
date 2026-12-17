"""Replay a signed timing counter, local zero tests and conditional adds.

The finite program is followed by alternating s01 and s00 instructions.
Each instruction consumes two cards. The real launch is displaced from its
nominal time by 46 times the counter. A probe at a nonnegative count selects
one of two stored cells. At the last positive comparison a second read takes
the conjunction of the complemented upper bit and the written lower bit.

Commands are inc, dec, tAB (test only), sAB (test and add NOR(A,B)).
The optional single-site flips are dependency experiments only.
"""

from __future__ import annotations

import argparse
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.quad.glider.quad_glider import word
from research.quad.rhythm.quad_rhythm import route
from research.general.rule30.rule30 import Row


WIDTH, TIME = 2524, 1932
PERIOD = 4*WIDTH
ROUTES = {
    '00': 'DDAAAAADABDDDBDADA', '01': 'DDAAADBBBBDADDDADA',
    '10': 'DDAAADBDBABDDADBDA', '11': 'DDAAADBDBBDDBDBDBA',
    'gain': 'ADBDBADAADDDADBDBA', 'spend': 'ADBDBAADDDBDBBDADA',
}
MARK = word(0x3636CA37C8, 38), word(0x1973F1DD4, 33)
Program = tuple[str, ...]


@lru_cache(maxsize=12)
def card(name: str, q: int = 0) -> str:
    return route(3, ROUTES[name], 23*q)


def pair(op: str) -> tuple[str, str]:
    if op == 'inc':
        return '00', 'gain'
    if op == 'dec':
        return 'spend', '10'
    if len(op) == 3 and op[0] in 'ts' and set(op[1:]) <= {'0', '1'}:
        return op[1:], 'gain' if op[0] == 's' else '10'
    raise ValueError('use inc, dec, tAB or sAB with binary A and B')


def fill(i: int) -> str:
    return 's00' if i % 2 else 's01'


def initial(ops: Program) -> Row:
    """A fixed absolute phase on the left, blank on the right."""
    bits = ''.join(card(name) for op in reversed(ops) for name in reversed(pair(op)))
    tail = ''.join(card(name)[::-1] for i in range(len(ops), len(ops)+2)
                   for name in pair(fill(i)))
    return Row(bits + MARK[0], -len(bits), tail, '0')


def replay(ops: Program, copies: int = 0, edit: tuple[int, str] | None = None,
           backend: str = 'auto') -> tuple[str, list[int]]:
    """Check the microscopic trace, not just the final marker."""
    if copies < 0:
        raise ValueError('negative number of extra instructions')
    steps = ops + tuple(fill(i) for i in range(len(ops), len(ops)+copies))
    flip = None
    events = []
    counts = [0]

    def watch(t, j, expected):
        events.append((t, j+t, str(expected)))

    for i, op in enumerate(steps):
        one, two = pair(op)
        action = edit[1] if edit and edit[0] == i else None
        if action is not None and action not in ('zero', 'reply', 'gain', 'spend'):
            raise ValueError('unknown intervention')
        nominal, j = 2*TIME*i, -2*WIDTH*i
        n = counts[-1]
        t, k = nominal + 46*n, j-WIDTH
        q = int(one in ('00', 'spend'))
        if action == 'zero':
            if n <= 0 or one == 'spend':
                raise ValueError('zero flip needs a positive probe')
            flip = nominal+2, nominal+2+j-3
            watch(nominal+2, j-3, '01')
            t, n = nominal, 0
        else:
            watch(t, j, MARK[0])
        if action == 'spend':
            if one != 'spend':
                raise ValueError('spend flip needs dec')
            flip = t, t+j-89
        if action == 'reply':
            if op != 's01' or n <= 0:
                raise ValueError('reply flip needs a positive s01')
            flip = t+1035, t+1035+k+1144
            q = 1

        if one != 'spend' and n >= 0:
            a, b = map(int, one)
            for r in range(n+1):
                start = nominal+46*r
                z = int(r == n)
                watch(start, k+1144, f'{b}{a}')
                if action != 'zero':
                    watch(start+2, j-3, f'{z}1')
                if action != 'reply' or start+1081 <= t+1035:
                    watch(start+1081, k+1143, f'{z | (1-b)}{b ^ (1-z)}{a ^ z}')
                if action != 'reply' or start+1082 <= t+1035:
                    watch(start+1082, k+1143, a & (b ^ z))
            watch(t+1102, k+1112, q)

        t1 = t + TIME + 23*q - 46*(one == 'spend') + 46*(action == 'spend')
        if action == 'gain':
            if not q or two != 'gain':
                raise ValueError('gain flip needs an enabled gain')
            flip = t1, t1+k-57
        watch(t1, k, MARK[q])
        watch(t1, k-WIDTH, card(two, q))
        for r in (1, 2, 5):
            for pos in (2435, 2467):
                watch(t, k-WIDTH*r+pos, 0)
                watch(t1, k-WIDTH*r+pos, q)
        n += q*(two == 'gain') - (action == 'gain') - (one == 'spend') + (action == 'spend')
        counts.append(n)
        watch(nominal+2*TIME+46*n, j-2*WIDTH, MARK[0])

    if edit is not None and flip is None:
        raise ValueError('intervention is outside the trace')
    if not events:
        watch(0, 0, MARK[0])
    events.sort()
    windows = [(t, i, len(bits)) for t, i, bits in events]
    name, got = sample(initial(ops), windows, backend, flip=flip)
    for (t, i, bits), seen in zip(events, got, strict=True):
        if seen != bits:
            raise AssertionError((t, i-t, bits[:70], seen[:70]))
    return name, counts


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ops', nargs='*')
    parser.add_argument('--copies', type=int, default=4)
    parser.add_argument('--backend', default='auto')
    args = parser.parse_args()
    engine, trace = replay(tuple(args.ops), args.copies, backend=args.backend)
    print(f'{engine}   ' + ' '.join(map(str, trace)))
