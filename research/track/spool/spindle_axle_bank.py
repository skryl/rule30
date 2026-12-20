"""Run a generated eight-phase register through independent Boolean records."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import cone, first, sample
from research.general.rule30.rule30 import Row
from research.general.weighted.weighted import encoded, TRIT
from research.track.spool import spindle_axle as axle

# Two opcode commands, independent input A/M, then six opcode commands.
# A swaps 0 and 1. B swaps 1 and 2. M maps 0,1,2 to 1,2,1.
MICRO = (
    "20202011", "10022010", "22201201", "11201201",
    "20220111", "12012201", "10122010", "10220111",
    "10201201", "10012201", "12102201", "20012201",
    "11220111", "22220111", "10102201", "20102201",
)


class Board(NamedTuple):
    row: Row
    mark: tuple[int, int]
    begin: int
    end: int
    register: int
    cutoff: int
    count: int


class Trace(NamedTuple):
    engine: str
    before: str
    input_bits: str
    states: str
    guards: str
    output: str
    cutoff: int
    alarm: int | None


def command(op, d):
    if not isinstance(op, int) or not 0 <= op < 16 or d not in (0, 1):
        raise ValueError("each record requires a four-bit opcode and a binary literal")
    u = MICRO[op]
    return " "+(u[:2]+str(2*d)+u[2:]).translate(str.maketrans("012", "ABM"))


def layout(word, payload, program, ordinal=0, pos=0, margin=0):
    """Exact initial cone through the detector cutoff.

    The infinite cap starts strictly west of the entire sampled cone.
    Use this representation only through the indicated alarm deadline.
    """
    if margin < 0:
        raise ValueError("negative margin")
    script = "AB"+"".join(command(*e) for e in program)+" M"
    base = axle.layout(word, payload, ordinal, pos, capped=False)
    T, m = base.time, len(program)
    gap = 2*(3*T//5+3)+1+m % 2
    port = -20*gap
    start = port-652
    target = start-2954*m-346
    begin = T+12*gap+432
    end = begin+1956*m+228
    point = 7-40*(end+margin)
    cutoff = end+12*(123*(end//24)+5*margin-1)+10
    strips = encoded(script, port, 0)
    assert strips.start == target
    initial = Row(base.row.data, base.row.start+T-base.port, base.row.left)
    data = strips.data[:-16]+cone(initial, port, initial.start+len(initial.data))
    x = Row(data, -point, strips.left)
    tick, p = base.mark
    mark = tick, p+T-base.port-target-point
    return Board(x, mark, begin, end, start-target-point, cutoff, m)


def replay(word, payload, program, backend="auto", *, ordinal=0, pos=0, margin=0,
           change=None, detector=False):
    """Observe each raw record before and after consumption and optionally scan site 0."""
    b = layout(word, payload, program, ordinal, pos, margin)
    if change is not None and not -1 <= change <= b.count:
        raise ValueError("change must be -1 for the generated bit or an existing guard index")
    windows = [(0, b.register-2954*i-882, 1) for i in range(b.count)]
    windows.append((*b.mark, 1))
    flip = b.mark if change == -1 else None
    for i in range(b.count+1):
        t = b.begin+1956*i
        j = b.register-2954*i+t
        windows.extend(((t, j, 16), (t+2, j+6, 1)))
        if change == i:
            flip = t+2, j+6
    windows.append((b.end, b.register-2954*b.count-346+b.end, 16))
    engine, raw = sample(b.row, windows, backend, flip=flip)
    bits = "".join(raw[:b.count])
    states = "".join(str(TRIT.states.index(s)) for s in raw[b.count+1:-1:2])
    guards = "".join(raw[b.count+2:-1:2])
    output = str(TRIT.states.index(raw[-1])-1)
    hit = first(b.row, "0100", b.cutoff, backend, vertical=True, flip=flip)[1] if detector else None
    return Trace(engine, raw[b.count], bits, states, guards, output, b.cutoff, hit)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("payload")
    parser.add_argument("program", nargs="*", help="hex opcode and operand, for example 61 E0 81")
    parser.add_argument("--ordinal", type=int, default=0)
    parser.add_argument("--pos", type=int, default=0)
    parser.add_argument("--margin", type=int, default=0)
    parser.add_argument("--change", type=int, help="flip a guard index, or -1 for the generated bit")
    parser.add_argument("--detector", action="store_true",
                        help="also scan the much larger stationary detector cone")
    args = parser.parse_args()
    args.program = [(int(c, 16), int(d)) for c, d in args.program]
    result = replay(**vars(args))
    print(result.engine, "generated", result.before, "inputs", result.input_bits)
    print("controller", result.states, "guard complements", result.guards, "final", result.output)
    if args.detector:
        print("first 0100 ending", result.alarm, "through", result.cutoff)
