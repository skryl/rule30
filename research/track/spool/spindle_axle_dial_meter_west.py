"""One generated high-phase mark can drive two persistent westbound carriers."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.track.spool import spindle_axle_dial as dial
from research.track.spool import spindle_axle_dial_meter as meter
from research.track.spool import spindle_axle_dial_meter_guard as guard
from research.track.spool.spindle_axle_dial_meter_cycle import bits, rays, SEAM
from research.track.spool.spindle_axle_dial_meter_fold import MASK
from research.transit.west import transit_west as west

ROUTE = ("122312210231201", "122313200331001")
SENSE = ((12, 0, 1), (0, 0, 0))
INVERT = ((0, 3),)


class Board(NamedTuple):
    row: Row
    source: tuple[int, int]
    time: int
    gates: west.Script
    armed: int | None
    through: int | None


class Trace(NamedTuple):
    engine: str
    mark: int
    initial: int
    values: tuple[int, ...]
    outputs: tuple[tuple[int, int], ...]


def _wall(t, left, size):
    period = west.digits(west.wall(t, left, 28))
    return (period * (size // 28 + 1))[:size]


def _under(data, ticks, clock):
    clock = (clock * (ticks // len(clock) + 1))[:ticks]
    # The reverse sweep runs from right to left. Discard the loader's
    # default alternating padding and retain only the prescribed word.
    return _inverse(data, ticks, clock)[-len(data):]


@lru_cache(maxsize=3)
def _station(time, commands, width):
    # The inverse of a pulse restores the 28-period carrier after
    # at most 28 additional cells. Only compute the active suffix.
    size = min(width, 28 * len(commands) + 1)
    tower = west.digits(west.program(time, commands, size))
    y = _wall(time, 1-width, width-size) + tower + "0"*14
    y = _under(y, 42, guard._pairs(0x354AB28B4CD, 0xD4AAB4CCAA, 42))
    y = _under(y+bits(guard.SEED, 49), 102,
               guard._pairs(0x9A59EAA6154B51A2F3E52D2A, 0x55651AE51ACCD1530A152B3F, 96))
    return _under(y+bits(MASK, 120), time-144, guard._pairs(*rays(SEAM, 12, 12), 12))


def layout(word, payload, *, program=SENSE, gates=INVERT, armed=1,
           ordinal=0, pos=0, scale=1, crop=None):
    """The uncropped board uses the proved background on both half-lines.

    Supply crop=k only to replay through output visit k (zero-based).
    That mode retains every required cone and omits remote western rays.
    """
    if scale < 1 or armed not in (0, 1, None):
        raise ValueError("invalid scale or branch enable")
    if crop is not None and crop < 0:
        raise ValueError("negative observation horizon")
    gates = tuple(gates)
    if any(a not in (0, 1) or g not in range(16) for a, g in gates):
        raise ValueError("gates are pairs (binary operand, truth table in 0..15)")
    source = dial.layout(word, payload, [], ordinal, pos)
    nominal = source.begin+(1752+3456*scale)*len(program)+1080
    guards = nominal//110+2
    time = nominal+216*guards+144
    assert time % 4 == 0
    commands = west.pulses(gates, time)
    if armed is not None:
        commands = commands[:-7]+ROUTE[armed]
    end = time+len(commands)
    last = 4364 if armed is None else 268
    width = 28*(time+end)+1 if crop is None else 2*(len(commands)+last+4*crop)+16
    y = _station(time, commands, width)
    register = 208-2*time
    start = register-24-len(y)
    assert start == 1-width-2*time
    bank = "".join(guard.record(*e, scale) for e in reversed(program))
    data = (y+bits(SEAM, 24)+dial.commands("A")*guards+
            dial.commands("BPBMB")+bank+source.row.data[346:])
    tick, site = source.mark
    mark = tick, site-source.row.start+start+len(data)-len(source.row.data)
    row = Row(data, start, _wall(0, start-28, 28)[::-1])
    return Board(row, mark, time, gates, armed, crop)


def observe(board, *, last=8, flip=None, backend="auto"):
    """Return actual raw cells. The optional flip is a diagnostic."""
    if board.armed is None:
        raise ValueError("use the counter observer for the standard seven-pulse exit")
    if last < 0 or (board.through is not None and last > board.through):
        raise ValueError("requested visit outside the retained cone")
    n = board.time
    end = n + 16*len(board.gates)
    edit = {None: None, "source": board.source, "input": (n, 15-n),
            "decision": (end, 15-end)}[flip]
    queries = [(*board.source, 1)]
    for j in range(len(board.gates)+1):
        t = n+16*j
        queries.append((t, 15-t, 1))
    for k in range(last+1):
        t = end+27+4*k
        queries.append((t, 15-t, 8))
    if board.through is not None:
        assert min(i-t for t, i, _ in queries) >= board.row.start
    engine, values = sample(board.row, queries, backend=backend, flip=edit)
    rows = values[2+len(board.gates):]
    return Trace(engine, int(values[0]), int(values[1]),
                 tuple(map(int, values[2:2+len(board.gates)])),
                 tuple((int(s[0]), int(s[7])) for s in rows))


def motor(board, *, last=8, flip=None, backend="auto"):
    """Raw two-bit counter. The low test is 200 ticks before visit zero.

    Sampling precedes a diagnostic edit at that tick. The high edit
    takes place immediately after the first reported visit.
    """
    if board.armed != 0:
        raise ValueError("only the unarmed exit selects this register")
    if last < 0 or (board.through is not None and last > board.through):
        raise ValueError("requested visit outside the retained cone")
    n = board.time
    end = n + 16*len(board.gates)
    start = end+15+268
    edit = {None: None, "source": board.source, "input": (n, 15-n),
            "decision": (end, 15-end), "low": (start-200, 44-(start-200)),
            "high": (start, 132-start)}[flip]
    queries = [(t, i-t, 1) for t in range(start, start+4*last+1, 4) for i in (44, 132)]
    if board.through is not None:
        assert min(i-t for t, i, _ in queries) >= board.row.start
    _, values = sample(board.row, queries, backend=backend, flip=edit)
    return tuple(int(q)+2*int(d) for q, d in zip(values[::2], values[1::2], strict=True))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("payload")
    parser.add_argument("--ordinal", type=int, default=0)
    parser.add_argument("--pos", type=int, default=0)
    parser.add_argument("--scale", type=int, default=1)
    parser.add_argument("--arm", type=int, choices=[0, 1], default=1)
    parser.add_argument("--last", type=int, default=8)
    parser.add_argument("--crop", action="store_true", help="only retain the needed cone")
    parser.add_argument("--flip", choices=["source", "input", "decision"])
    parser.add_argument("--program", type=meter.parse, nargs="*", default=SENSE)
    args = parser.parse_args()
    x = layout(args.word, args.payload, program=args.program, ordinal=args.ordinal,
               pos=args.pos, scale=args.scale, armed=args.arm, crop=args.last if args.crop else None)
    print("source", x.source, "input", x.time, "exit", x.time+16*len(x.gates))
    print(observe(x, last=args.last, flip=args.flip))
    if not x.armed:
        print("counter", motor(x, last=args.last, flip=args.flip))
