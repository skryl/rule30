"""Replay an autonomous conjunction trigger and a stream of gated reads.

The 523-cell records are assembled from the same two temporal paths
as quad_hidden. All observations are made by orbits.sample after the
entire input has been assembled. No cell is changed during the run.
"""

from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import product

from research.general.orbits.orbits import sample
from research.quad.hidden import quad_hidden as hidden
from research.general.rule30.rule30 import Row

WIDTH = 523
START = 210
TICKS = 390
TRIGGER = 510
MARKER = 4
PAD = hidden.columns(hidden.PAD, 13, 4)
ACTIVE = hidden.columns(hidden.ACTIVE, 242, 6)
BASE = int(hidden.WORDS[0][::-1], 2)


def assemble(plan: str, durations: tuple[int, ...]) -> int:
    """Encounter order is right to left. Undo the arrival phase locally."""
    p, elapsed, word = 19, 0, 0
    for letter, delay in zip(plan, durations, strict=True):
        columns, offset = (PAD, 4) if letter == 'D' else (ACTIVE, 6)
        phase = (p-elapsed) % 46
        piece = sum((v >> phase & 1) << i for i, v in enumerate(columns))
        word = (word << len(columns)) | piece
        p = (p + offset + delay) % 23
        elapsed += delay
    return word


# A 13-cell path is D and a 242-cell active path is A.
WORDS = (assemble('DADAD', (9, 172, 12, 185, 12)),
         assemble('DAADD', (9, 172, 178, 19, 12)))
REFERENCE = assemble('ADAD', (0, 0, 0, 0))
FIRST = REFERENCE ^ assemble('AADD', (0, 0, 0, 0))
LAST = REFERENCE ^ assemble('DAAD', (0, 0, 0, 0))
assert FIRST < (1 << 268) and LAST % (1 << 270) == 0


def word(value: int, width: int) -> str:
    return f'{value & ((1 << width)-1):0{width}b}'[::-1]


def gate(a: int, b: int) -> str:
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError('expected binary controls')
    return word(REFERENCE ^ (FIRST*a) ^ (LAST*b), TRIGGER)


@lru_cache(None)
def tile(bit: int, phase: int) -> str:
    return word(hidden.evolve(WORDS[bit] | (BASE << WIDTH), phase % 46), WIDTH)


def initial(data: str, a: int, b: int, higher: str = '') -> Row:
    """Both data strings start next to the trigger."""
    if set(data+higher) - set('01'):
        raise ValueError('expected binary records')
    n = len(data)
    records = ''.join(tile(int(data[i]), (20+24*i) % 46) for i in reversed(range(n)))
    left = ''.join(tile(0, (20+24*i) % 46)[::-1] for i in range(n, n+23))
    upper = ''.join(hidden.WORDS[int(d)] for d in higher)
    return Row(records + gate(a, b) + upper, -n*WIDTH, left, hidden.WORDS[0])


def readings(data: str, a: int, b: int, visits: int) -> list[tuple[int, int, str]]:
    q = a & b
    expected = [(0, 19, str(a)), (0, 270, str(b))]
    for i in range(visits):
        d = int(data[i]) if i < len(data) else 0
        time = START + TICKS*i
        base = -WIDTH*(i+1)
        z = q ^ d
        expected.extend([
            (time, time+base, tile(d, 0)),
            (time, time+base+WIDTH, '0010' if q else '01'),
            (time+23, time+23+base+40, str(1-d)),
            (time+181, time+181+base+267, f'{1-d}0{1-q}'),
            (time+182, 136-133*i-2, f'00{z}'),
            (time+183, 135-133*i, str(z)),
            (time+186, 139-133*i, str(q & d)),
        ])
        if i+1 < len(data):
            for clock in (181, 233, 390):
                expected.append((time+clock, time+clock+base-WIDTH,
                                 tile(int(data[i+1]), (clock+24) % 46)))
    return sorted(expected)


def replay(data: str, a: int, b: int, visits: int, higher: str = '',
           backend: str = 'auto') -> tuple[str, str]:
    x = initial(data, a, b, higher)
    expected = readings(data, a, b, visits)
    method, windows = sample(x, [(t, j, len(bits)) for t, j, bits in expected], backend)
    at = {}
    for actual, (t, j, target) in zip(windows, expected, strict=True):
        if actual != target:
            raise AssertionError((a, b, data, t, j, target, actual))
        at[t, j] = actual
    return method, ''.join(at[396+390*i, 139-133*i] for i in range(visits))


def check(backend: str = 'auto') -> None:
    cases = 0
    for a, b in product((0, 1), repeat=2):
        for data in ('', '0', '1', '00', '01', '10', '11', '1011001010', '01'*32):
            method, _ = replay(data, a, b, len(data)+2, '010011', backend)
            cases += 1
    print(f'Passed {cases} ordinary orbits using {method}.')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data', nargs='?', default='10100110')
    parser.add_argument('--inputs', choices=('00', '01', '10', '11'), default='11')
    parser.add_argument('--visits', type=int)
    parser.add_argument('--higher', default='')
    parser.add_argument('--backend', default='auto')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        check(args.backend)
        return
    visits = len(args.data) if args.visits is None else args.visits
    if visits < 1:
        parser.error('at least one visit is required')
    a, b = map(int, args.inputs)
    method, reports = replay(args.data, a, b, visits, args.higher, args.backend)
    print(f'{method}, {visits} gated reads')
    print('record   tick    site   report')
    for i, value in enumerate(reports):
        print(f'{i:6} {396+390*i:6} {139-133*i:7} {value:>8}')


if __name__ == '__main__':
    main()
