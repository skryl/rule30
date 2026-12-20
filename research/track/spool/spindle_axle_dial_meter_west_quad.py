"""Two physical bits and 64 synchronized gate choices on ordinary Rule 30."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial_meter_west_loop as loop

# Index is L + 2*H. The lower output is unary on L. The upper output
# can be any Boolean expression on (L,H), read before the update.
RAW = (
    "33321202320030", "33321303222030", "33321202310300", "33321303203000",
    "33311130010300", "33313010332030", "33311130032030", "33313010310300",
)
AUXILIARY = (
    ("33332013332320300", "33330212030"),
    ("33311303133203", "33332330222030"),
)
ACTIONS = (
    (0, 0, 0, 0), (0, 0, 2, 0), (1, 1, 1, 1), (1, 1, 3, 1),
    (2, 1, 0, 1), (2, 1, 0, 3), (3, 0, 1, 0), (3, 0, 1, 2),
)
NAMES = {
    "hold": 2+4*12, "toggle": 1+4*12, "not": 2+4*3, "and": 2+4*8,
    "or": 2+4*14, "xor": 2+4*6, "nand": 2+4*7, "nor": 2+4,
    "dec": 1+4*9, "inc": 1+4*6, "zero": 4, "drop": 4*12,
}


class Board(NamedTuple):
    row: Row
    count: int
    time: int = 0
    source: tuple[int, int] | None = None


class Trace(NamedTuple):
    engine: str
    mark: int | None
    states: tuple[int, ...]
    copies: tuple[int, ...]
    terminal: tuple[int, int, int]


def parse(text):
    if text in NAMES:
        return NAMES[text]
    key = int(text)
    if key not in range(64):
        raise ValueError("gate number must be 0 through 63")
    return key


def table(key):
    if key not in range(64):
        raise ValueError("expected six truth-table bits")
    return tuple((key >> (i % 2) & 1) + 2*(key >> (i+2) & 1) for i in range(4))


def _then(a, b):
    return tuple(b[i] for i in a)


@lru_cache(maxsize=1)
def scripts():
    """Fixed four-element truth tables only. No input bits are inspected."""
    moves = [_then(a, b) for a in ACTIONS for b in ACTIONS] + [ACTIONS[7], (0, 0, 2, 2)]
    chosen = {(0, 1, 2, 3): ()}
    for _ in range(3):
        nxt = {}
        for a, code in chosen.items():
            for i, b in enumerate(moves):
                nxt.setdefault(_then(a, b), code+(i,))
        chosen = nxt
    return tuple(chosen[table(key)] for key in range(64))


def parts(key):
    """Each triple has six legs totalling exactly 84 ticks."""
    if key not in range(64):
        raise ValueError("expected six truth-table bits")
    for move in scripts()[key]:
        if move < 64:
            yield RAW[move//8]
            yield RAW[move%8]
        else:
            yield from AUXILIARY[move-64]


def pulses(program):
    """Compile the necessary pulse prefix from local six-bit instructions."""
    p = b""
    for key in reversed(program):
        for text in reversed(tuple(parts(key))):
            p = bytes(map(int, text)) + p
            for _ in range(3):
                p = loop._drive(p)[:-1]
    assert len(p) == 66*len(program)
    return p


def west(program):
    """Solve one pair of rays farther west per iteration."""
    p = pulses(program)
    pairs = []
    while p:
        pairs.append(f"{p[0]:02b}")
        p = loop._drive(p)[:-1]
    return "".join(pairs)[::-1]


def literal(initial):
    if initial not in range(4):
        raise ValueError("initial state must be 0 through 3")
    return f"{0x3c30+(initial%2)*0x280+(initial//2)*0x8000:016b}"[::-1]


def finite(program, initial=0):
    data = west(program) + literal(initial)
    return Board(Row(data, 1-132*len(program)), len(program))


def linked(word, payload, program, low=0, *, ordinal=0, pos=0, scale=1):
    """Exact finite cone of the linked row. The generated mark supplies H."""
    if low not in (0, 1):
        raise ValueError("low must be a single bit")
    x = loop._source(word, payload, (), ordinal, pos, scale, lambda _: (west(program), "0"),
                     literal(low)[:-1])
    return Board(x.row, len(program), x.time, x.source)


def observe(board, *, flip=None, backend="auto"):
    """Sample only the register sites. The observer doesn't receive a program.

    In a separate diagnostic run flip the high cell after a specified number
    of gates, or flip the earlier generated source mark after recording it.
    """
    if flip == "source" and board.source is None:
        raise ValueError("source changes require a linked board")
    if flip not in (None, "source") and flip not in range(board.count):
        raise ValueError("flip index out of range")
    queries = [(*board.source, 1)] if board.source else []
    edit = board.source if flip == "source" else None
    for i in range(board.count+1):
        t, j = board.time+84*i, -board.time-48*i
        queries.extend((t, j+k, 1) for k in (8, 10, 16))
        if flip == i:
            edit = t, j+16
    assert min(j-t for t, j, _ in queries) >= board.row.start
    engine, raw = sample(board.row, queries, backend=backend, flip=edit)
    mark = int(raw[0]) if board.source else None
    bits = tuple(map(int, raw[int(board.source is not None):]))
    states = tuple(lo+2*hi for lo, hi in zip(bits[0::3], bits[2::3], strict=True))
    t, hi, _ = queries[-1]
    return Trace(engine, mark, states, bits[1::3], (t, hi-8, hi))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="+", type=parse, metavar="gate")
    parser.add_argument("--initial", type=int, default=0, help="low bit only when linked")
    parser.add_argument("--cycles", type=int, default=1, help="replay a finite cone")
    parser.add_argument("--linked", nargs=2, metavar=("WORD", "PAYLOAD"))
    parser.add_argument("--flip", type=lambda s: s if s == "source" else int(s))
    args = parser.parse_args()
    if args.cycles <= 0:
        parser.error("expected at least one cycle")
    gates = args.program * args.cycles
    if args.linked:
        x = linked(*args.linked, gates, args.initial)
    else:
        x = finite(gates, args.initial)
    print("cells", len(x.row.data), "mark", x.source, "start", x.time)
    print(observe(x, flip=args.flip))
