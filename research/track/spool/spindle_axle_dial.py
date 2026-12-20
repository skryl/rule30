"""Observe physical in-place XOR writes and their later use in an eight-phase run."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import cone, first, sample
from research.general.packets.relay import expand
from research.general.rule30.rule30 import Row
from research.general.weighted.weighted import encoded, TRIT
from research.track.spool import spindle_axle as axle
from research.track.spool.spindle_axle_bank import Board


# The first three commands steer the incoming trit. The final four read it.
MICRO = (
    "1102020", "1010201", "2010201", "1101201",
    "2220201", "1220201", "1110201", "2222201",
    "1100201", "0200201", "1200201", "1102201",
    "1011201", "1012201", "2012201", "1102202",
)
# Order here is physical west to east. The trit arrives from the east.
OPERANDS = (
    "BBBAABBBBAABAAABAAAAAA", "BBAAAABAABABABBABABAAA",
)
DIRECT = (
    "BBAAAAAABBABABBABABAAA", "BBAABBBBAABAAABAABAAAA",
)


class Trace(NamedTuple):
    engine: str
    generated: str
    literals: str
    stored: str
    incoming: str
    written: str
    states: str
    output: str
    cutoff: int
    alarm: int | None


def commands(ops):
    return encoded(ops, 0, 0).data[:-16]


def record(op, d):
    if not isinstance(op, int) or not 0 <= op < 16 or d not in (0, 1):
        raise ValueError("each record requires a four-bit opcode and a binary literal")
    ops = MICRO[op].translate(str.maketrans("012", "ABM"))
    return commands(ops[3:])+expand(OPERANDS[d])+commands(ops[:3])


def layout(word, payload, program, ordinal=0, pos=0, margin=0):
    """Build the exact cone through the detector deadline.

    As with the direct register replay, the far western closing cap is
    outside this cone. Use Lean for infinite returns and permanent silence.
    """
    if margin < 0:
        raise ValueError("negative margin")
    base = axle.layout(word, payload, ordinal, pos, capped=False)
    T, m = base.time, len(program)
    gap = 2*(3*T//5+3)+1
    port = -20*gap
    start = port-652
    target = start-2644*m-346
    begin = T+12*gap+432
    end = begin+1752*m+228
    point = 7-40*(end+margin)
    cutoff = end+12*(123*(end//24)+5*margin-1)+10
    exit_tape = encoded(" M", 0, 0)
    bank = "".join(record(op, d) for op, d in reversed(program))
    stock = exit_tape.data[:-16]+bank+commands("AB")
    assert len(stock) == port-target
    initial = Row(base.row.data, base.row.start+T-base.port, base.row.left)
    data = stock+cone(initial, port, initial.start+len(initial.data))
    x = Row(data, -point, exit_tape.left)
    tick, p = base.mark
    mark = tick, p+T-base.port-target-point
    return Board(x, mark, begin, end, start-target-point, cutoff, m)


def replay(word, payload, program, backend="auto", *, ordinal=0, pos=0, margin=0,
           change=None, detector=False):
    """Read literal, storage, trit, physical XOR result and every later state."""
    b = layout(word, payload, program, ordinal, pos, margin)
    if change is not None and not -1 <= change < b.count:
        raise ValueError("use -1 for the source or a valid record index")
    windows = [(0, b.register-2644*i-1227, 1) for i in range(b.count)]
    windows.append((*b.mark, 1))
    flip = b.mark if change == -1 else None
    for i in range(b.count):
        t = b.begin+1752*i
        j = b.register-2644*i
        at = j-1227
        windows.extend(((t, j+t, 16), (t+648, j-978+t+648, 16),
                        (t+816, at+t+816, 1), (t+821, at+t+821, 1)))
        if change == i:
            flip = t+821, at+t+821
    last = b.begin+1752*b.count
    stop = b.register-2644*b.count
    windows.extend(((last, stop+last, 16), (b.end, stop-346+b.end, 16)))
    engine, raw = sample(b.row, windows, backend, flip=flip)
    literals = "".join(raw[:b.count])
    records = raw[b.count+1:]
    states = "".join(str(TRIT.states.index(s)) for s in records[:-1:4])
    incoming = "".join(str(TRIT.states.index(s)) for s in records[1:-2:4])
    stored = "".join(records[2:-2:4])
    written = "".join(records[3:-2:4])
    output = str(TRIT.states.index(raw[-1])-1)
    hit = first(b.row, "0100", b.cutoff, backend, vertical=True, flip=flip)[1] if detector else None
    return Trace(engine, raw[b.count], literals, stored, incoming, written, states, output, b.cutoff, hit)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("payload")
    parser.add_argument("program", nargs="*", help="hex opcode and operand, for example 61 E0 81")
    parser.add_argument("--ordinal", type=int, default=0)
    parser.add_argument("--pos", type=int, default=0)
    parser.add_argument("--margin", type=int, default=0)
    parser.add_argument("--change", type=int, help="flip one computed site or -1 for the generated bit")
    parser.add_argument("--detector", action="store_true", help="scan site zero through the deadline")
    args = parser.parse_args()
    args.program = [(int(c, 16), int(d)) for c, d in args.program]
    result = replay(**vars(args))
    print(result.engine, "generated", result.generated, "operands", result.literals)
    print("at 816", result.stored, "trits", result.incoming, "at 821", result.written)
    print("controller", result.states, "final", result.output)
    if args.detector:
        print("first 0100 ending", result.alarm, "through", result.cutoff)
