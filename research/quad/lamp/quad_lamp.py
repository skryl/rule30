"""Replay a Rule 30 arithmetic program and watch one fixed site at every tick.

Use the quad_branch syntax. The compiler needs only the instructions, input
bit and the number of extra observation ticks. It prepares exactly the
initial cells needed by the finite replay, in increasing physical order.
"""

from __future__ import annotations

import argparse
from functools import cache
from subprocess import run

from research.general.orbits import orbits
from research.quad.branch import quad_branch as branch
from research.quad.table import quad_table as table
from research.quad.tally import quad_tally as tally
from research.general.round_trip import round_trip
from research.general.trit_latch.trit_latch import previous, temporal_columns

SIGNAL = '01000010'


def inverse(raw: str, ticks: int, pairs) -> str:
    """Solve leftward over a finite target with given chronological boundary."""
    if ticks == 0:
        return raw
    if branch.PRELOAD.is_file() and ticks * len(raw) >= 100_000:
        drive = ''.join(map(str, pairs))
        result = run([branch.PRELOAD, 'auto'], input=f'{ticks} {drive} {raw}\n',
                     text=True, check=True, capture_output=True)
        _, bits = result.stdout.splitlines()
        if len(bits) != len(raw):
            raise RuntimeError('incomplete output from preload_fast')
        return bits
    n = len(raw)
    data = int(raw, 2).to_bytes((n+7)//8, 'little')
    for t in reversed(range(ticks)):
        data = previous(data, pairs[t % len(pairs)])
    return format(int.from_bytes(data, 'little') & ((1 << n)-1), f'0{n}b')


@cache
def columns() -> tuple[int, ...]:
    """Generate a ten-tick glide from its two right boundary columns."""
    a, b = 817, 142
    data = []
    for i in range(134):
        data.append(a)
        wrap = (15 >> i) & 1 if i < 6 else data[i-6] & 1
        a, b = ((a >> 1) | (wrap << 9)) ^ (a | b), a
    assert data[105:120] == data[119:134]
    return tuple(data[:119])


def column(i: int) -> int:
    if i < 0:
        return 142
    return columns()[i if i < 105 else 105 + (i-105) % 14]


@cache
def edge(i: int) -> tuple[int, ...]:
    """Boundary in inverse order for the free suffix after i hops."""
    pairs = []
    for d in reversed(range(10)):
        n = 16*i + 9-d
        pairs.append((column(n) >> d & 1) + 2*(column(n-1) >> d & 1))
    return tuple(pairs)


def rail(m: int, extra: int) -> str:
    """FastReturn.rail to width 16*m+extra using one inverse suffix pass."""
    first, period = temporal_columns()
    target = (first + period*(1+extra//816))[:extra][::-1]
    pairs = [p for i in range(m) for p in edge(i if i < 7 else 7+i % 7)]
    suffix = inverse(target, 10*m, pairs[::-1])
    stem = '111100' + ''.join(str(i & 1) for i in columns()[:105])
    repeating = ''.join(str(i & 1) for i in columns()[105:])
    header = (stem + repeating*(16*m//14+1))[:16*m]
    return suffix + header[::-1]


def emit(raw: str, ticks: int, commands: int, responses: int) -> str:
    """Prepend the specified interface, keeping every bit of the free suffix."""
    header, pairs = [], []
    for t in reversed(range(ticks)):
        a, b = commands >> t & 1, responses >> t & 1
        prior = [a]
        for bit in header:
            a, b = bit ^ (a | b), a
            prior.append(a)
        pairs.append(a+2*b)
        header = prior
    return inverse(raw, ticks, pairs[::-1]) + ''.join(map(str, reversed(header)))


def controller(m: int, extra: int) -> str:
    """A 20-tick turn, then m glides, ending with the fixed latched receiver."""
    raw = emit(rail(m, extra), 14, 12375, 8080)
    return emit(raw + format(92, '08b'), 6, 29, 0)


def layout(ops: branch.Program) -> tuple[int, int, int]:
    ticks = sum(map(branch.ticks, ops))
    hops = 5*(ticks+28)+34
    source = 6*hops+8-ticks+sum(map(branch.width, ops))
    return source, hops, ticks+28+10*hops


def cone(ops: branch.Program, bit: int, extra: int = 42) -> str:
    """Compile sites −end−14 through end+1, end = landing + extra."""
    if bit not in (0, 1) or extra < 0:
        raise ValueError('expected one selector bit and nonnegative extra ticks')
    source, hops, finish = layout(ops)
    end = finish + extra
    raw = controller(hops, 15+extra)
    raw = inverse(raw, 8, (1, 1, 1, 2, 1, 2, 1, 2)) + '1000001'
    for op in reversed(ops):
        raw = inverse(raw, table.TIME, table.LINE) + table.TRACK
        if isinstance(op, str):
            raw = inverse(raw, table.TIME, table.LINE) + table.table(op)
        else:
            raw = inverse(raw, 358, table.LINE[8:]+table.LINE[:8]) + table.INLET
            raw = inverse(raw, 2, (3, 0)) + '111'
            cards = ''.join(branch.phase32(c) for cmd in reversed(op)
                            for c in reversed(tally.pair(cmd)))
            raw = (inverse(raw, 2682+3864*len(op), table.LINE[30:]+table.LINE[:30])
                   + cards + branch.phase32('gain') + branch.HEADER)
    assert len(raw) == source + end + 14
    raw += table.MARK[bit].ljust(42, '0')
    assert len(raw) <= 2*end+16
    return raw.ljust(2*end+16, '0')


def expected(ops: branch.Program, bit: int) -> int:
    """Comparison model for testing. Unused by cone()."""
    for op in ops:
        if isinstance(op, str):
            bit = int(op[bit])
        else:
            n = bit
            for cmd in op:
                a, b = tally.pair(cmd)
                n += int(a == '00' and b == 'gain') - int(a == 'spend')
            if n < 0:
                raise ValueError('negative count at terminal comparison')
            bit = int(n == 0)
    return bit


def windows(raw: str, end: int, backend: str) -> tuple[str, list[str]]:
    """Read every 16-bit window at absolute sites −14 through 1."""
    if backend == 'python' or (backend == 'auto' and not orbits.EXE.is_file()):
        x = int(raw[::-1], 2)
        data = []
        for t in range(end+1):
            data.append(format((x >> (end-t)) & 65535, '016b')[::-1])
            x ^= (x >> 1) | (x >> 2)
        return 'python', data
    request = raw+'\n'+''.join(f'{t} {end-t} 16\n' for t in range(end+1))
    result = run([orbits.EXE, backend], input=request, check=True,
                 text=True, capture_output=True)
    engine, *data = result.stdout.splitlines()
    if len(data) != end+1 or any(len(s) != 16 for s in data):
        raise RuntimeError('incomplete output from orbit_fast')
    return engine, data


def replay(ops: branch.Program, bit: int, extra: int = 42, backend: str = 'auto'):
    source, hops, finish = layout(ops)
    end = finish + extra
    answer = expected(ops, bit)
    engine, data = windows(cone(ops, bit, extra), end, backend)
    trace = ''.join(s[-1] for s in data)
    starts = [i for i in range(end+1) if trace.startswith(SIGNAL, i)]
    hits = [i for i, s in enumerate(data) if s == round_trip.PATTERN]
    assert hits == (list(range(finish, end+1, 17)) if answer else [])
    assert starts == (list(range(finish+1, end+2-len(SIGNAL), 17)) if answer else [])
    return dict(backend=engine, source=source, hops=hops, landing=finish,
                last_tick=end, answer=answer, spatial=hits, temporal=starts)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ops', nargs='*')
    parser.add_argument('--bit', type=int, choices=(0, 1), default=0)
    parser.add_argument('--extra', type=int, default=42)
    parser.add_argument('--backend', default='auto')
    args = parser.parse_args()
    print(replay(branch.program(' '.join(args.ops)), args.bit, args.extra, args.backend))


if __name__ == '__main__':
    main()
