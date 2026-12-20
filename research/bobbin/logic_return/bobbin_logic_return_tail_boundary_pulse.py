"""A NAND accumulator whose output becomes the next raw command.

The installer accepts only the operand list and the initial bit. It
never executes NAND. One operand per step is stored in the finite deck.
The accumulator is produced in flight. Cell flips are optional diagnostics.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pin import (
    BODY, PRIOR,
)
from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair import (
    HEAD, HISTORY, emit, field,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


ARM = (0x402B8C91C322C6B, 61, '020202122001212002020122012200212212001212')
WORD = 0x63C27EE6F8
DRIVE = '12121212121212000122001212020201'
PREP = field('010011000000')
OFFSET = '0001100011000000'
OUT = field('01011000000'+'00'+OFFSET+'00')
SELECT = field('01101000'+OFFSET)


def _append_field(builder, raw, pulses):
    builder.append(int(raw[::-1], 2), len(raw), HISTORY*pulses)


def _arm(builder):
    word, width, prior = ARM
    builder.append(word, width, prior[::-1])


def _slot(builder, b):
    # Arm generated the first site of the 18-ray header, using its
    # incoming state. Only the remaining 17 rays are now supplied.
    builder.append(0x5624 >> 1, 17, PRIOR[::-1])
    _append_field(builder, BODY, 19)
    emit(builder, 'C')
    _append_field(builder, PREP, 10)
    builder.append(WORD + (b == '0'), 40, DRIVE[::-1])
    _append_field(builder, OUT, 26)
    builder.append(0xAB, 8, '212121'[::-1])
    _append_field(builder, SELECT, 21)
    _arm(builder)


def prepare(initial, operands):
    """Compile a finite board with zeroes to both sides."""
    if initial not in (0, 1) or set(operands)-{'0', '1'}:
        raise ValueError('expected an initial bit and binary operands')
    builder = _Compiler()
    builder.append(HEAD[initial], 16, '')
    _arm(builder)
    for b in operands:
        _slot(builder, b)
    if (builder.width, builder.depth) != (77+1599*len(operands), 42+1063*len(operands)):
        raise AssertionError('wrong deck footprint')
    return Row(f'{builder.word:0{builder.width}b}', 1-builder.width)


def command(j):
    return 42+1063*j, -34-536*j


def operand(j):
    """The stored bit is active low."""
    return 461+1063*j, -252-536*j


class Replay(NamedTuple):
    engine: str
    accumulator: str
    active_low: str


def observe(row, count, *, change=(), invert=(), backend='auto'):
    """Sample actual cells. Diagnostics flip each pin after its read."""
    if count < 0 or any(i not in range(count) for i in (*change, *invert)):
        raise ValueError('expected a nonnegative count and valid flip indices')
    windows = [(*command(i), 1) for i in range(count+1)]
    windows.extend((*operand(i), 1) for i in range(count))
    flips = [command(i) for i in change]+[operand(i) for i in invert]
    engine, data = sample(row, sorted(windows), backend, flips=sorted(flips))
    return Replay(engine, ''.join(data[::2]), ''.join(data[1::2]))


def oracle(initial, operands, *, change=(), invert=()):
    states = [str(int(initial))]
    for j, b in enumerate(operands):
        a = (states[-1] == '1') ^ (j in change)
        fresh = (b == '1') ^ (j in invert)
        states.append('0' if a and fresh else '1')
    return ''.join(states)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('initial', type=int, choices=[0, 1])
    parser.add_argument('operands')
    args = parser.parse_args()
    row = prepare(args.initial, args.operands)
    r = observe(row, len(args.operands))
    if (r.accumulator != oracle(args.initial, args.operands)
            or r.active_low != ''.join(str(1-int(b)) for b in args.operands)):
        raise AssertionError('physical NAND mismatch')
    print(f'{r.engine}   {len(args.operands)} generated command updates')
    print('Accumulator', r.accumulator)
    print('Operand pin', r.active_low)


if __name__ == '__main__':
    main()
