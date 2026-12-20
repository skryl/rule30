"""One-bit head port for the four-state pending-pad machine.

The ordinary-orbit check compiles a finite *supplied* command stream.
Live pin flips are diagnostics. They are never part of the clean replay.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_tail_boundary_four import (
    commands, table,
)
from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair import (
    BOOT, HEAD, HISTORY, emit, field,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PRIOR = '012201220122012'
BODY = field('1110000'+'000110011000000')
ENCODE = (2, 0, 1, 3)


class Replay(NamedTuple):
    engine: str
    head: str
    gate: str


def slot(builder, phase, bit):
    builder.append(0x5624+int(bit), 18, PRIOR[::-1])
    builder.append(int(BODY[::-1], 2), len(BODY), HISTORY*19)
    for op in 'CMCCT' if phase == 4 else 'TCRRR':
        emit(builder, op)


def prepare(bits, mode=0, phase=0):
    """Only the command string and boot state are installed."""
    if set(bits)-{'0', '1'} or mode not in range(4) or phase not in range(5):
        raise ValueError('expected binary commands, state 0..3, phase 0..4')
    b, h = divmod(ENCODE[mode], 2)
    builder = _Compiler()
    builder.append(HEAD[h], 16, '')
    builder.append(0xBB+4*b, 8, '12')
    builder.append(BOOT, 84, HISTORY*5)
    for j, bit in enumerate(bits):
        slot(builder, (phase+j) % 5, bit)
    if builder.width != 108+783*len(bits):
        raise AssertionError('unexpected slot footprint')
    return Row(f'{builder.word:0{builder.width}b}', 1-builder.width)


def head(j):
    return 62+523*j, -46-260*j


def gate(j):
    return 69+523*j, -45-260*j


def observe(row, count, *, flips=(), backend='auto'):
    """Sample only two raw cells per command, the input and active-low gate."""
    if count <= 0 or any(j not in range(count) for j in flips):
        raise ValueError('invalid count or diagnostic slot')
    windows = [(*f(j), 1) for j in range(count) for f in (head, gate)]
    engine, data = sample(row, windows, backend, flips=[head(j) for j in flips])
    return Replay(engine, ''.join(data[::2]), ''.join(data[1::2]))


def oracle(bits, mode=0, phase=0):
    """Reference levels. A raw low requests insertion."""
    out = []
    for j, bit in enumerate(bits):
        out.append('0' if mode == 0 and bit == '1' else '1')
        mode = table((phase+j) % 5, int(bit))[mode]
    return ''.join(out)


def replay(n, *, backend='auto'):
    data = list(commands(n))
    bits = ''.join(str(a.bit) for a in data)
    result = observe(prepare(bits), len(bits), backend=backend)
    if result.head != bits or result.gate != oracle(bits):
        raise AssertionError('physical gate mismatch')
    return result


def exception(levels):
    """On the promise, the first low on either cadence is the report."""
    return next((j for j, b in enumerate(levels) if j % 5 in (0, 4) and b == '0'), None)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('units', type=int)
    args = parser.parse_args()
    result = replay(args.units)
    print(f'{result.engine}   {len(result.head)} supplied commands')
    print('Insertion requests', [j for j, v in enumerate(result.gate) if v == '0'])
    j = exception(result.gate)
    if j is not None:
        t, x = gate(j)
        print(f'First exceptional low at command {j}, phase {j % 5}, tick {t}, site {x}')


if __name__ == '__main__':
    main()
