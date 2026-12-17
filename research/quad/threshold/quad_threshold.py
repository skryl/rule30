"""A signed sum selects the first appearance of a fixed stationary word.

Every operation is a quad_tally instruction. The encoding uses a single
592-fold expansion, two decrements and a trailer of inert operations.
Observe just site -54 at every tick. No controller reads the answer.
"""

from __future__ import annotations

import argparse
from io import StringIO
from subprocess import run

from research.general.orbits import orbits
from research.quad.tally import quad_tally as tally
from research.quad.lamp.quad_lamp import inverse
from research.quad.table.quad_table import LINE
from research.general.trit_latch.trit_latch import temporal_columns

SITE = -54
PATTERN = '0010111100010'
PAUSE = 't10'


def code(ops: tally.Program) -> tally.Program:
    for op in ops:
        tally.pair(op)
    return (tuple(op for op in ops for _ in range(592)) +
            ('dec', 'dec') + (PAUSE,)*(37*len(ops)+15))


def receiver(ticks: int, width: int) -> str:
    """Prepare only the lower initial interval needed by the observation."""
    first, period = temporal_columns()
    wall = (first + period*(1+width//816))[:width-13][::-1]
    target = wall + format(5078, '013b')[::-1]
    return inverse(target, ticks, LINE[44:]+LINE[:44])


def cone(word: tally.Program, extra: int = 34) -> str:
    """Initial sites [SITE-end, SITE+end], end = 3864*len(word)+extra."""
    if extra < 0 or not word:
        raise ValueError('expected a nonempty physical program and nonnegative extra ticks')
    ticks = 3864*len(word)
    end = ticks + extra
    data = ''.join(tally.card(c) for op in reversed(word) for c in reversed(tally.pair(op)))
    raw = receiver(ticks, 68+extra) + data + tally.MARK[0]
    assert len(raw) <= 2*end+1
    return raw.ljust(2*end+1, '0')


def trace(raw: str, backend: str) -> tuple[str, str]:
    """Every ordinary tick of the stationary column on an exact light cone."""
    end = len(raw)//2
    if backend == 'python' or (backend == 'auto' and not orbits.EXE.is_file()):
        x = int(raw[::-1], 2)
        bits = []
        for t in range(end+1):
            bits.append(str(x >> (end-t) & 1))
            x ^= (x >> 1) | (x >> 2)
        return 'python', ''.join(bits)
    request = StringIO()
    request.write(raw+'\n')
    for t in range(end+1):
        request.write(f'{t} {end-t} 1\n')
    result = run([orbits.EXE, backend], input=request.getvalue(), text=True,
                 check=True, capture_output=True)
    engine, _, data = result.stdout.partition('\n')
    bits = data.replace('\n', '')
    if len(bits) != end+1:
        raise RuntimeError('incomplete output from orbit_fast')
    return engine, bits


def total(ops: tally.Program) -> int:
    """Reference sum for comparison. Unused in code(), cone() and trace()."""
    value = 0
    for op in ops:
        a, b = tally.pair(op)
        value += int(a == '00' and b == 'gain') - int(a == 'spend')
    return value


def replay(ops: tally.Program, extra: int = 34, backend: str = 'auto'):
    word = code(ops)
    engine, bits = trace(cone(word, extra), backend)
    first = bits.find(PATTERN)
    balance = total(ops)
    expected = (3864*len(word)-92+116104*balance if balance <= 0 else -1)
    assert first == expected, (first, expected)
    return dict(backend=engine, total=balance, slots=len(word), site=SITE,
                first_start=first if first >= 0 else None,
                first_complete=first+12 if first >= 0 else None,
                last_tick=len(bits)-1)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ops', nargs='*')
    parser.add_argument('--extra', type=int, default=34)
    parser.add_argument('--backend', default='auto')
    args = parser.parse_args()
    print(replay(tuple(args.ops), args.extra, args.backend))


if __name__ == '__main__':
    main()
