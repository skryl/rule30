"""Replay a finite prefix of the one-cell input to the Bobbin alarm.

In Lean the repeating exterior supplies the entire execution. Here the
compiler builds just enough of it to watch the requested number of blocks.
"""
from argparse import ArgumentParser

from research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pulse import (
    _append_field, field,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pulse_alarm import _rewind
from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.forward_loom_bobbin.overview import forward_loom_bobbin as bobbin
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def prepare(a, west, polarity=True):
    """Place a common western field and the independent bit at site 56."""
    if a not in (0, 1) or not west or set(west)-{'0', '1'}:
        raise ValueError('expected a bit and a nonempty binary field')
    builder = _Compiler()
    builder.append(2*a, 2, '')
    builder.append(0x36, 8, '0')
    _append_field(builder, field('11010000'), 7)
    if polarity:
        builder.append(0xC4, 10, '0202020')
    else:
        builder.append(0x300, 10, '2121200'[::-1])
    if (builder.width, builder.depth) != (150, 92):
        raise AssertionError('incorrect entry geometry')
    word = _rewind(builder, west)+f'{builder.word:0150b}'
    return Row(word, 58-len(word))


def replay(a, d=0, blocks=1, backend='auto'):
    if blocks < 0 or d < 0:
        raise ValueError('expected nonnegative sizes')
    row = prepare(a, bobbin.panel(d, blocks, backend))
    windows = [(92+bobbin.PERIOD*j, 0, 11) for j in range(7*blocks+1)]
    engine, data = sample(row, windows, backend)
    packets = {bobbin.packet(j): c for c, j in bobbin.PHASE.items()}
    states = ''.join(next(c for w, c in packets.items() if word.startswith(w))
                     for word in data)
    return engine, states


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('a', type=int, choices=(0, 1))
    parser.add_argument('--blocks', type=int, default=1)
    parser.add_argument('--pads', type=int, default=0)
    args = parser.parse_args()
    print(replay(args.a, args.pads, args.blocks))
