"""Stationary alarms after NAND or threshold/reload instructions.

Only the instruction words and timing parameters enter the alarm compiler.
The ordinary Rule 30 runner supplies the actual decisions and alarm bits.
The Lean theorems cover all times. The fast replay defaults to three
samples around the predicted read date.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.logic_return import bobbin_logic_return_tail_boundary_pulse as pulse
from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.general.grid_revisit import grid_revisit_visit_quad_meet_loop as loop
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.turn import hidden_tile_turn as turn


@dataclass(frozen=True)
class Layout:
    tick: int
    ray: int
    count: int
    size: int

    @property
    def port(self):
        return 10*self.size+59+59*self.count

    @property
    def offset(self):
        return self.tick-self.ray-self.port

    @property
    def date(self):
        return self.tick+78*self.count+80+68*self.size


@lru_cache(maxsize=4)
def _alarm(size, count, negate):
    target = turn._stripe(-198, -194) + turn.MARKER[:-1]
    tape = turn._inverse(target, 1, '00') + '001'
    cold = (turn.WORDS[0]*(3*size+1))[-(78*size+1):]
    terminal = turn._inverse(tape, 68*size+10, turn.DRIVE)+cold
    data = turn._under(terminal, 69)+turn.packet('I')
    for _ in range(count-1):
        data = turn._under(data, 78)+turn.packet('I')
    return turn._under(data, 78)+turn.packet('N' if negate else 'I')


def _rewind(builder, target):
    """Prepare a western continuation with the bit-parallel inverse."""
    opened, hot = builder.planes
    # Bit zero in these planes is the last inverse level. Pair 01
    # represents a hot trit and 10 represents a warm one.
    tone = ''.join('1' if hot >> j & 1 else '2' if opened >> j & 1 else '0'
                   for j in reversed(range(builder.depth)))
    return turn._inverse(target, builder.depth, tone)


def _receiver(builder, layout, negate):
    if builder.depth != layout.tick:
        raise AssertionError('incorrect receiver entry date')
    prefix = _rewind(builder, _alarm(layout.size, layout.count, negate))
    start = layout.port-layout.tick-len(prefix)
    if start != -202-4*(layout.date-1):
        raise AssertionError('wrong alternating exterior phase')
    return start, prefix+f'{builder.word:0{builder.width}b}'


def nand(a, operands):
    """Compile the board of BoundaryPulse.Nand.Signal."""
    if a not in (0, 1) or set(operands)-{'0', '1'}:
        raise ValueError('expected binary operands')
    builder = _Compiler()
    builder.append(pulse.HEAD[a], 16, '')
    pulse._arm(builder)
    for bit in operands:
        pulse._slot(builder, bit)
    t = 42+1063*len(operands)
    layout = Layout(t, 76+1599*len(operands), 1, (11*(t+147)+49)//10)
    start, data = _receiver(builder, layout, False)
    return Row(data, start, '01', '0'), layout


def _finish(builder, k, b):
    builder.append(0, 0, loop.Q[::-1]*(8*k))
    builder.append(int(loop.toggle.install(b).data, 2) % (1 << 31), 31, '')
    builder.append(loop.SHIELD, 126, loop.COMMON[::-1])
    pulse._append_field(builder, '0001'+loop.field('0100'), 3)
    pulse._arm(builder)


@lru_cache(maxsize=4)
def _program(ops, k, b):
    """Western half-line independent of input count."""
    builder = _Compiler()
    for op in ops:
        op.append(builder)
    _finish(builder, k, b)
    t = 182+96*k+sum(o.ticks for o in ops)
    w = 319+sum(o.size for o in ops)
    n = (11*(t+20*78+69)+49)//10
    layout = Layout(t, w, 1+(w+10*n+118-t) % 20, n)
    if layout.offset % 20 or builder.width != w+1-36:
        raise AssertionError('eastern phase alignment failed')
    start, data = _receiver(builder, layout, True)
    return start, data, layout


def countdown(h, ops, k, b=1, backend='auto'):
    """Compile Watch.Program without testing any of the thresholds.

    Each k must fit the count entering its instruction, as in the Lean
    legality hypothesis. A word that waits longer is outside the theorem.
    """
    if min(h, k) < 0 or b not in (0, 1):
        raise ValueError('expected two nonnegative counts and one bit')
    start, data, layout = _program(tuple(ops), k, b)
    shift = 6080*(h//45+1)
    tick = 96*(45-h % 45)
    source = loop.toggle.install()
    _, (payload,) = sample(source, [(tick, tick-shift-35, shift+36)], backend)
    return Row(data+payload, start, '01', source.right), layout


@dataclass(frozen=True)
class Replay:
    engine: str
    signal: int
    alarms: tuple[int, ...]


def observe(row, layout, *, scan=False, backend='auto', flip=None):
    ticks = range(0 if scan else layout.date-1, layout.date+2)
    pin = (layout.tick, layout.port, 1)
    windows = sorted([pin]+[(t, -194, len(turn.MARKER)) for t in ticks])
    engine, values = sample(row, windows, backend, flip=flip)
    read = dict(zip(windows, values, strict=True))
    return Replay(engine, int(read[pin]),
                  tuple(t for t in ticks if read[t, -194, len(turn.MARKER)] == turn.MARKER))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('initial', type=int)
    parser.add_argument('operands', nargs='?', default='')
    parser.add_argument('--reload', action='store_true',
                        help='run a threshold and invert the result by reloading one or zero')
    parser.add_argument('--scan', action='store_true')
    args = parser.parse_args()
    if args.reload:
        row, layout = countdown(args.initial, (loop.Op(0, 1, 1, 0),), 0)
    else:
        row, layout = nand(args.initial, args.operands)
    print(layout, observe(row, layout, scan=args.scan))


if __name__ == '__main__':
    main()
