"""Run serial signed branches followed by a recurrent counter-controlled gate."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial as dial
from research.track.spool import spindle_axle_dial_meter as meter

SEAM = 0x1C4071
ZERO = 0x17734B2
MASK = (0xF736B90, 0xF736A4B)
# Public pair is high bit first, matching Cycle.encoded.
PRE = ((3, 0, 2, 1), (0, 3, 1, 2))
Q = (0x9210, 0x8710)


class Board(NamedTuple):
    row: Row
    mark: tuple[int, int]
    gates: tuple[tuple[int, int], ...]
    start: int
    maximum: int


class Result(NamedTuple):
    engine: str
    generated: int
    controllers: tuple[int, ...]
    visits: tuple[tuple[int, int, int], ...]


def bits(x, n):
    return f"{x:0{n}b}"[::-1]


@lru_cache(maxsize=16)
def rays(mask, period, ticks):
    """Two known boundary rays. Times increase towards the high bits."""
    if ticks % period:
        raise ValueError("incomplete driver period")
    a = b = 0
    for t in range(period):
        a |= (mask & 1) << t
        b |= (mask >> 1 & 1) << t
        mask ^= mask >> 1 | mask >> 2
    mul = ((1 << ticks)-1)//((1 << period)-1)
    return mul*a, mul*b


def rewind(word, ticks, *, post=False):
    """Invert a moving half-line by bit-parallel suffix parity.

    F(x)_i = x_i XOR (x_{i+1} OR x_{i+2}). Given the two traces
    to the east and the final bit, this is a backwards XOR scan.
    """
    a, b = rays((SEAM << 26) | ZERO, 24, ticks) if post else rays(SEAM, 12, ticks)
    full = (1 << ticks)-1
    data = bytearray(len(word))
    for i in range(len(word)-1, -1, -1):
        column = a | b
        shift = 1
        while shift < ticks:
            column ^= column >> shift
            shift *= 2
        if word[i] == "1":
            column ^= full
        a, b = column, a
        data[i] = 48+(a & 1)
    return data.decode("ascii")


def serial(continuation, nominal):
    return rewind(rewind(continuation, 24, post=True)+bits(ZERO, 26), nominal)+bits(SEAM, 24)


def unit(op, literal, sign):
    if sign not in meter.DELAY:
        raise ValueError("a signed step must be -1, 0 or 1")
    return dial.commands(meter.DELAY[sign])*16+dial.record(op, literal)


def layout(word, payload, tests, final, *, mode=0, pair=0, ordinal=0, pos=0):
    """No signed sum or arrival time is computed during row construction.

    Site zero is the left data ray at time zero. Sites farther west
    cannot affect the reported probes. The replay truncates the fixed
    alternating left tail outside this exact cone.
    """
    if mode not in (0, 1) or pair not in range(4):
        raise ValueError("expected a binary mode and a two-bit pair")
    source = dial.layout(word, payload, [], ordinal, pos)
    end = source.row.data[:346]
    seed = bits((MASK[mode] << 2) | PRE[mode][pair], 30)
    data = rewind(seed, 8664*len(final)+228)+bits(SEAM, 24)+end
    data += "".join(unit(*e) for e in reversed(final))
    assert len(data) == 13076*len(final)+400
    slots = []
    for block in reversed(tests):
        slots.append(len(data))
        data = serial(data, 2184*len(block)+228)+end
        data += "".join(meter.record(*e) for e in reversed(block))
    slots.append(len(data))
    data = serial(data, source.begin+228)+source.row.data
    mark = source.mark[0], source.mark[1]+len(data)-len(source.row.data)-source.row.start
    now = source.begin+252
    gates = [(now, slots.pop())]
    for block in tests:
        now += 2184*len(block)+252
        gates.append((now, slots.pop()))
    return Board(Row(data), mark, tuple(gates), now+8664*len(final)+228, len(final))


def observe(board, *, backend="auto", flip=None):
    """Probe raw controller words and the first two adjacent data rays.

    The observation horizon is the number of records, independent of
    their operands. The proved visit interval ends at the signed sum.
    A q1 payload has no leading positive signal, so an ordinary quiet
    sample alone does not distinguish that terminal case from waiting.
    """
    w = [(*board.mark, 1)]
    w.extend((t, t+j, 16) for t, j in board.gates)
    for k in range(board.maximum+1):
        t = board.start+192*k+29
        w.extend([(t, t, 18), (t+7, t+7, 2)])
    engine, data = sample(board.row, w, backend, flip=flip)
    size = len(board.gates)
    controls = tuple(Q.index(int(bits_[::-1], 2)) for bits_ in data[1:1+size])
    visits = []
    for raw, new in zip(data[1+size::2], data[2+size::2]):
        visits.append((int(raw[:2], 2), int(raw[10]), int(new, 2)))
    return Result(engine, int(data[0]), controls, tuple(visits))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("payload")
    parser.add_argument("program", type=meter.parse, nargs="*")
    parser.add_argument("--test", type=meter.parse, nargs="+", action="append", default=[])
    parser.add_argument("--ordinal", type=int, default=0)
    parser.add_argument("--pos", type=int, default=0)
    parser.add_argument("--mode", type=int, default=0)
    parser.add_argument("--pair", type=int, default=0)
    parser.add_argument("--switch", type=int, help="alter the single generated mode bit at this visit")
    args = parser.parse_args()
    x = layout(args.word, args.payload, args.test, args.program, mode=args.mode,
               pair=args.pair, ordinal=args.ordinal, pos=args.pos)
    flip = None
    if args.switch is not None:
        t = x.start+192*args.switch+29
        flip = t, t+10
    result = observe(x, flip=flip)
    print(result.engine, "input", result.generated, "serial controllers", result.controllers)
    for k, (old, pin, new) in enumerate(result.visits):
        print("tick", x.start+192*k+29, "data", old, "pin", pin, "after seven ticks", new)
