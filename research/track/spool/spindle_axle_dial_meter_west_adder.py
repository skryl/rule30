"""A six-tick, single-pass Rule 30 full adder with live sum-to-carry reuse."""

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


class Board(NamedTuple):
    row: Row
    width: int
    time: int
    source: tuple[int, int] | None


class Trace(NamedTuple):
    engine: str
    source: int | None
    first: int
    second: int
    carry: tuple[int, ...]
    sums: tuple[int, ...]
    value: int


def commands(width, a, d):
    """Each least-significant-first pair supplies two separate binary pulses."""
    if width < 1 or not (0 <= a < 1 << width and 0 <= d < 1 << width):
        raise ValueError("operands must fit a positive width")
    return "".join(f"{2-2*(a>>i&1)}0{2-2*(d>>i&1)}323" for i in range(width))


def compact(width, a, d):
    """No incoming sign, zero initial carry and a provable 4096**width return."""
    start = -216*width
    y = tape(commands(width, a, d), 1-start)
    return Board(Row(y, start, wall(start-36, 36)[::-1]), width, 0, None)


def transfer(first_width, second_width, a, b):
    """Decrement a with wrap and send the no-underflow bit to b."""
    if min(first_width, second_width) < 1:
        raise ValueError("both registers must have positive width")
    if not (0 <= a < 1 << first_width and 0 <= b < 1 << second_width):
        raise ValueError("inputs must fit their respective registers")
    return compact(first_width+second_width, a+(b << first_width), (1 << first_width)-1)


@lru_cache(maxsize=3)
def _station(time, code, size):
    y = tape(code, size) + "000"
    y = _under(y, 42, guard._pairs(0x354AB28B4CD, 0xD4AAB4CCAA, 42))
    y = _under(y+bits(guard.SEED, 49), 102,
               guard._pairs(0x9A59EAA6154B51A2F3E52D2A, 0x55651AE51ACCD1530A152B3F, 96))
    return _under(y+bits(MASK, 120), time-144, guard._pairs(*rays(SEAM, 12, 12), 12))


def linked(word, payload, width, a, d, *, ordinal=0, pos=0, scale=1, crop=False):
    """Inject the complement of a generated high-phase sign as initial carry."""
    if scale < 1:
        raise ValueError("expected positive scale")
    code = commands(width, a, d)
    src = dial.layout(word, payload, [], ordinal, pos)
    nominal = src.begin+(1752+3456*scale)*len(SENSE)+1080
    guards = nominal//110+2
    time = nominal+216*guards+144
    assert time % 3 == 0
    size = 12*width+1 if crop else 36*time+216*width+1
    y = _station(time, code, size)
    start = 197-2*time-24-len(y)
    assert start == 1-size-2*time
    bank = "".join(guard.record(*q, scale) for q in reversed(SENSE))
    data = (y+bits(SEAM, 24)+dial.commands("A")*guards+
            dial.commands("BPBMB")+bank+src.row.data[346:])
    tick, site = src.mark
    mark = tick, site-src.row.start+start+len(data)-len(src.row.data)
    return Board(Row(data, start, wall(start-36, 36)[::-1]), width, time, mark)


def observe(board, *, flip=None, after=0, backend="auto"):
    """Read both input bits, actual sums and all carries on an ordinary orbit.

    For a separate intervention use flip='source', or supply the zero-based
    sum digit to complement immediately after sampling it. A positive after
    shifts the start along a right-going ray on a compact board.
    """
    if after < 0 or (after and board.source is not None):
        raise ValueError("only compact replay permits an extra nonnegative delay")
    if flip == "source" and board.source is None:
        raise ValueError("a source edit requires a linked board")
    if flip not in (None, "source") and flip not in range(board.width):
        raise ValueError("edit must index a sum digit")
    t0 = board.time
    def point(t, ray):
        return after+t, after+ray-t

    queries = [(*board.source, 1)] if board.source else []
    for j in range(board.width):
        t = t0+6*j
        queries.extend((*point(t+s, i), 1) for s, i in ((0, 4), (0, 0), (2, 0), (4, 4)))
    queries.append((*point(t0+6*board.width, 4), 1))
    edit = board.source if flip == "source" else None
    if isinstance(flip, int):
        edit = point(t0+6*flip+4, 4)
    assert min(i-t for t, i, _ in queries) >= board.row.start
    engine, raw = sample(board.row, queries, backend=backend, flip=edit)
    mark = int(raw[0]) if board.source else None
    cells = tuple(map(int, raw[int(board.source is not None):]))
    first = sum((1-v) << j for j, v in enumerate(cells[1::4]))
    second = sum((1-v) << j for j, v in enumerate(cells[2::4]))
    carries = cells[0::4]
    sums = cells[3::4]
    value = sum(v << j for j, v in enumerate(sums+(carries[-1],)))
    return Trace(engine, mark, first, second, carries, sums, value)


def short_period(board, limit=65536):
    """Find a shorter exact return of the sealed right-moving memory window."""
    if board.source is not None:
        raise ValueError("compact boards only")
    n = 12*board.width+1
    start = x = int(board.row.data[-n:], 2)
    mask = (1 << n)-1
    for t in range(1, limit+1):
        x = (x ^ (x << 1 | x << 2)) & mask
        if x == start:
            return t
    return None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("a", type=int)
    parser.add_argument("d", type=int)
    parser.add_argument("--linked", nargs=2, metavar=("WORD", "PAYLOAD"))
    parser.add_argument("--transfer", type=int, metavar="SECOND_WIDTH")
    parser.add_argument("--ordinal", type=int, default=0)
    parser.add_argument("--scale", type=int, default=1)
    parser.add_argument("--crop", action="store_true", help="only keep the needed cone")
    parser.add_argument("--after", type=int, default=0)
    parser.add_argument("--flip", type=lambda s: s if s == "source" else int(s))
    args = parser.parse_args()
    if args.linked and args.transfer:
        parser.error("select linked or transfer mode")
    if args.linked:
        x = linked(*args.linked, args.width, args.a, args.d,
                   ordinal=args.ordinal, scale=args.scale, crop=args.crop)
    elif args.transfer:
        x = transfer(args.width, args.transfer, args.a, args.d)
    else:
        x = compact(args.width, args.a, args.d)
    z = observe(x, flip=args.flip, after=args.after)
    print("signal", x.source, "start", x.time, "length", len(x.row.data))
    print(z)
    if args.transfer:
        print("low", z.value % (1 << args.width), "positive", z.carry[args.width],
              "high", z.value >> args.width)
