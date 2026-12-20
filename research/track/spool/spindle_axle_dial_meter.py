"""Read a live signed timing register by its first ten-cell diagonal word."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial as dial

STOCK = (0x348CF6, 0x3A9CB0, 0x32AAEF, 0x3F19FE)
LABELS = ((0x3CD, 0x068), (0x36D, 0x096), (0x3B1, 0x03B), (0x316, 0x0D5))
WORDS = {format(w, "010b")[::-1]: (d, b) for d, pair in enumerate(LABELS)
         for b, w in enumerate(pair)}
DELAY = {0: "AA", 1: "BP", -1: "NA"}


class Board(NamedTuple):
    row: Row
    mark: tuple[int, int]
    begin: int
    register: int
    count: int
    nominal: int


class Result(NamedTuple):
    engine: str
    tick: int
    word: str
    residue: int
    incoming: int
    delay: int
    stored: int
    total: int
    toggled: bool


def record(f, d, sign):
    if sign not in DELAY:
        raise ValueError("the signed step must be -1, 0 or 1")
    return dial.commands(DELAY[sign])+dial.record(f, d)


def layout(word, payload, program, *, ordinal=0, pos=0):
    """Both tails are zero. The observer always watches sites t through t+9."""
    source = dial.layout(word, payload, [], ordinal, pos)
    n = len(program)
    nominal = source.begin+2184*n+228
    phase = (-nominal//12) % 4
    pre = format(STOCK[phase] | 0x1C4071 << 24, "048b")[::-1]
    bank = "".join(record(*e) for e in reversed(program))
    # Reuse the 346-site exit and the source, omitting the previous detector.
    data = pre+source.row.data[:346]+bank+source.row.data[346:]
    register = 36+3296*n+346
    tick, site = source.mark
    return Board(Row(data, -12), (tick, site+register-source.register), source.begin,
                 register, n, nominal)


def detect(row, through, *, backend="auto", flip=None):
    """No program, trit, residue or computed arrival date is used by this search."""
    windows = [(t, t, 10) for t in range(through+1)]
    engine, words = sample(row, windows, backend, flip=flip)
    for t, w in enumerate(words):
        if w in WORDS:
            return engine, t, w
    raise ValueError("the observation interval contained no meter event")


def observe(board, *, backend="auto", flip=None):
    engine, tick, mark = detect(board.row, board.nominal+12*board.count+27,
                                backend=backend, flip=flip)
    residue, incoming = WORDS[mark]
    t = tick-27
    _, (early, raw, latest) = sample(board.row, [(t, t-9, 17), (t+26, t+30, 6),
                                               (t+27, t+32, 1)], backend, flip=flip)
    stored = int(early[0]+early[-1], 2)
    total = int(raw[0]+raw[2]+raw[3], 2)
    toggled = raw[1] != latest
    assert residue == stored and incoming == int(raw[5])
    assert total == residue+incoming and toggled == bool(total % 4)
    assert (t-board.nominal) % 12 == 0
    return Result(engine, tick, mark, residue, incoming, (t-board.nominal)//12,
                  stored, total, toggled)


def edit(board, program, i, *, backend="auto"):
    """Choose the intervention site. This calculation is unnecessary for detection."""
    if i == -1:
        return board.mark
    if not 0 <= i < len(program):
        raise ValueError("use -1 for the source or an existing record index")
    b = int(sample(board.row, [(*board.mark, 1)], backend)[1][0])
    t = board.begin
    for f, d, sign in program[:i]:
        b = f >> (2*b+d) & 1
        t += 2184+12*sign*b
    t += 821
    return t, board.register-3296*i-1227+t


def parse(record):
    f, d, sign = record
    return int(f, 16), int(d), {"+": 1, "-": -1, ".": 0}[sign]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("payload")
    parser.add_argument("program", type=parse, nargs="*", help="hex opcode, operand, then +, - or .")
    parser.add_argument("--ordinal", type=int, default=0)
    parser.add_argument("--pos", type=int, default=0)
    parser.add_argument("--change", type=int, help="flip one computed control or -1 for the source")
    args = parser.parse_args()
    x = layout(args.word, args.payload, args.program, ordinal=args.ordinal, pos=args.pos)
    flip = None if args.change is None else edit(x, args.program, args.change)
    result = observe(x, flip=flip)
    print(result.engine, "first word", result.word, "at", result.tick)
    print("signed delay", result.delay, "stored", result.stored, "plus", result.incoming,
          "gives", result.total, "toggled", result.toggled)
