"""Variable-width additions steered by the previous physical nonzero flag."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial as dial
from research.track.spool import spindle_axle_dial_meter_guard as guard
from research.track.spool.spindle_axle_dial_meter_cycle import bits, rays, SEAM
from research.track.spool.spindle_axle_dial_meter_fold import MASK
from research.track.spool.spindle_axle_dial_meter_west import SENSE, _under
from research.track.spool.spindle_axle_dial_meter_west_three import tape, wall

OPS = ("310030", "000230", "000000", "310300")
RAIL = ("00002030", "00002323")


class Instruction(NamedTuple):
    width: int
    first: int
    second: int
    invert: int = 0

    def __str__(self):
        return f"{self.width}:{self.first}:{self.second}:{self.invert}"


class Board(NamedTuple):
    row: Row
    widths: tuple[int, ...]
    time: int
    source: tuple[int, int] | None


class Trace(NamedTuple):
    engine: str
    source: int | None
    values: tuple[int, ...]
    flags: tuple[int, ...]
    resets: tuple[int, ...]
    terminal: tuple[int, int]


def parse(text):
    try:
        a = Instruction(*map(int, text.split(":")))
    except (ValueError, TypeError) as e:
        raise ValueError("supply width:first:second[:invert]") from e
    validate(a)
    return a


def validate(a):
    if a.width < 1 or a.invert not in (0, 1):
        raise ValueError("positive width and binary invert required")
    if min(a.first, a.second) < 0 or max(a.first, a.second) >= 1 << a.width:
        raise ValueError("both numbers must fit the given width")


def _pair(p, q):
    high = (q >> 1) ^ int(p != 0)
    low = (q & 1) ^ (high | (p & 1))
    return low + 2*high


# Boundary control for a one-step advance of each adjacent two-ray pair.
CONTROL = tuple(tuple(_pair(p, q) for q in range(4)) for p in range(4))


def _drive(d):
    return bytes(CONTROL[p][q] for p, q in zip(d, d[1:] + b"\0", strict=True))


def route(invert, future):
    # Two layers of controls for rays 3..4, then one more for rays 5..6.
    rail = bytes(map(int, RAIL[invert]))
    return _drive(_drive(rail + _drive(b"\0" + future)))


def short(a):
    """The local map for digit i sees only operand pairs i and i+1."""
    validate(a)
    words = []
    for i in range(a.width-1):
        x, y = (a.first >> i) & 1, (a.second >> i) & 1
        parity = ((a.first ^ a.second) >> (i+1)) & 1
        op = 3*x if x == y else 1
        words.append(OPS[op ^ (3*parity)])
    words.append(OPS[0])
    return bytes(map(int, "".join(words)))


def wire(code):
    """Compile commands without any intermediate arithmetic or flag values."""
    stream = b""
    for a in reversed(code):
        invert = (a.first ^ a.second ^ a.invert) & 1
        stream = route(invert, short(a) + stream)
    return "".join(map(str, stream))


def compact(code):
    stream = wire(code)
    start = -36*len(stream)
    data = tape(stream, 1-start)+"000011"
    return Board(Row(data, start, wall(start-36, 36)[::-1]),
                 tuple(a.width for a in code), 0, None)


@lru_cache(maxsize=3)
def _station(time, west, tail):
    y = west + tail
    y = _under(y, 42, guard._pairs(0x354AB28B4CD, 0xD4AAB4CCAA, 42))
    y = _under(y+bits(guard.SEED, 49), 102,
               guard._pairs(0x9A59EAA6154B51A2F3E52D2A, 0x55651AE51ACCD1530A152B3F, 96))
    return _under(y+bits(MASK, 120), time-144, guard._pairs(*rays(SEAM, 12, 12), 12))


def linked(word, payload, code, *, ordinal=0, pos=0, scale=1, crop=False):
    stream = wire(code)

    def install(time):
        size = 2*len(stream)+1 if crop else 36*(time+len(stream))+1
        start = 1-size-2*time
        return tape(stream, size), wall(start-36, 36)[::-1]

    return _source(word, payload, code, ordinal, pos, scale, install)


def _source(word, payload, code, ordinal, pos, scale, install, tail="0000110"):
    if scale < 1:
        raise ValueError("expected positive scale")
    src = dial.layout(word, payload, [], ordinal, pos)
    nominal = src.begin+(1752+3456*scale)*len(SENSE)+1080
    guards = nominal//110+2
    time = nominal+216*guards+144
    assert time % 3 == 0
    west, period = install(time)
    size = len(west)
    y = _station(time, west, tail)
    start = 194+len(tail)-2*time-24-len(y)
    assert start == 1-size-2*time
    bank = "".join(guard.record(*q, scale) for q in reversed(SENSE))
    data = (y+bits(SEAM, 24)+dial.commands("A")*guards+
            dial.commands("BPBMB")+bank+src.row.data[346:])
    tick, site = src.mark
    mark = tick, site-src.row.start+start+len(data)-len(src.row.data)
    return Board(Row(data, start, period), tuple(a.width for a in code),
                 time, mark)


def observe(board, *, flip=None, after=0, backend="auto"):
    """The observer uses only the external clock and instruction widths.

    Flip selects the flag entering a zero-based instruction. The sample
    at the changed site is taken just before the diagnostic edit.
    """
    if after < 0 or (after and board.source is not None):
        raise ValueError("only compact replay permits an extra nonnegative delay")
    if flip == "source" and board.source is None:
        raise ValueError("a source edit requires a linked board")
    if flip not in (None, "source") and flip not in range(len(board.widths)):
        raise ValueError("edit must index a flag entering an instruction")

    def point(t, ray):
        return after+t, after+ray-t

    queries = [(*board.source, 1)] if board.source else []
    edit = board.source if flip == "source" else None
    t, j = board.time, 0
    for k, width in enumerate(board.widths):
        if flip == k:
            edit = point(t, j+8)
        queries.extend(((*point(t, j+8), 1), (*point(t+9, j+14), 1)))
        queries.extend((*point(t+9+6*i, j+10), 1) for i in range(width))
        t += 9+6*width
        j += 6
    final = point(t, j+8)
    queries.append((*final, 1))
    if board.source is not None:
        assert min(i-t for t, i, _ in queries) >= board.row.start
    engine, raw = sample(board.row, queries, backend=backend, flip=edit)
    cells = iter(map(int, raw))
    mark = next(cells) if board.source else None
    flags, resets, values = [], [], []
    for width in board.widths:
        flags.append(next(cells))
        resets.append(next(cells))
        values.append(sum(next(cells) << i for i in range(width)))
    flags.append(next(cells))
    return Trace(engine, mark, tuple(values), tuple(flags), tuple(resets), final)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("code", nargs="+", type=parse, metavar="width:a:b[:invert]")
    parser.add_argument("--linked", nargs=2, metavar=("WORD", "PAYLOAD"))
    parser.add_argument("--ordinal", type=int, default=0)
    parser.add_argument("--scale", type=int, default=1)
    parser.add_argument("--crop", action="store_true", help="only keep the needed source cone")
    parser.add_argument("--after", type=int, default=0)
    parser.add_argument("--flip", type=lambda s: s if s == "source" else int(s))
    args = parser.parse_args()
    if args.linked:
        x = linked(*args.linked, args.code, ordinal=args.ordinal, scale=args.scale, crop=args.crop)
    else:
        x = compact(args.code)
    print("signal", x.source, "start", x.time, "length", len(x.row.data))
    print(observe(x, flip=args.flip, after=args.after))
