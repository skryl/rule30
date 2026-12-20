"""A signed tape drives a true periodic alarm on the zero branch."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.lamp_stop import borrow_bell_eighteen as memory
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial_meter_guard as guard

PATTERN = f"{0x3537FA5:028b}"[::-1]+"1"


class Board(NamedTuple):
    row: Row
    time: int
    source: tuple[int, int]


@lru_cache(maxsize=4)
def western(time):
    """The receiver sees only a nominal arrival, before any data are loaded."""
    pad = memory.target(time)
    delay = time-144
    first = guard._pairs(0x354AB28B4CD, 0xD4AAB4CCAA, 42)
    second = guard._pairs(0x9A59EAA6154B51A2F3E52D2A, 0x55651AE51ACCD1530A152B3F, 96)
    third = guard._pairs(*guard.rays(guard.SEAM, 12, 12), 12)
    word = pad.data
    for ticks, clock, extra in ((42, first, ""), (102, second, guard.bits(guard.SEED, 49)),
                                (delay, third, guard.bits(guard.MASK, 120))):
        traces = (clock*(ticks//len(clock)+1))[:ticks]
        word = memory._inverse(word+extra, ticks, traces)[3*ticks:]
    if pad.start+len(word) != 176-time:
        raise AssertionError("inconsistent timing receiver")
    return Row(word, pad.start, pad.left)


def layout(word, payload, program, *, ordinal=0, pos=0, close=True, scale=1):
    """By default, a final neutral record separates count from output bit."""
    if scale < 1:
        raise ValueError("scale must be positive")
    if close:
        program = [*program, (0, 0, 0)]
    x = guard.dial.layout(word, payload, [], ordinal, pos)
    nominal = x.begin+(1752+3456*scale)*len(program)+1080
    guards = nominal//110+2
    time = nominal+216*guards+144
    r = western(time)
    bank = "".join(guard.record(*e, scale) for e in reversed(program))
    data = (r.data+guard.bits(guard.SEAM, 24)+guard.dial.commands("A")*guards+
            guard.dial.commands("BPBMB")+bank+x.row.data[346:])
    tick, site = x.mark
    source = tick, site-x.row.start+r.start+len(data)-len(x.row.data)
    return Board(Row(data, r.start, r.left), time, source)


def observe(board, visits=12, *, edit=None, backend="auto"):
    if visits < 1:
        raise ValueError("positive visit count required")
    flip = {None: None, "contact": (board.time, 7), "source": board.source}[edit]
    first = board.time+21
    windows = [(t, -36, 29) for t in range(first+18*visits)]
    engine, raw = sample(board.row, windows, backend, flip=flip)
    return engine, tuple(t for t, cells in enumerate(raw) if cells == PATTERN)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word", help="try 00000 or 00100")
    cli.add_argument("--balance", action="store_true", help="subtract the same charge")
    cli.add_argument("--edit", choices=("source", "contact"))
    cli.add_argument("--visits", type=int, default=12)
    args = cli.parse_args()
    orders = [(12, 0, 1)]
    if args.balance:
        orders.append((12, 0, -1))
    x = layout(args.word, "1", orders)
    print("source", x.source, "contact", x.time, "first report slot", x.time+21)
    print(observe(x, args.visits, edit=args.edit))
