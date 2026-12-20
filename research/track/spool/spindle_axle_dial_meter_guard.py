"""An unbounded signed zero test starts a stationary Boolean instruction tape."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.lamp_stop import borrow_toggle_contact as contact
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.track.spool import spindle_axle_dial as dial
from research.track.spool import spindle_axle_dial_meter as meter
from research.track.spool.spindle_axle_dial_meter_cycle import bits, rays, SEAM
from research.track.spool.spindle_axle_dial_meter_fold import MASK

SEED = 0x133929AEBFC5


class Board(NamedTuple):
    row: Row
    time: int
    register: int
    script: str
    source: tuple[int, int]


def _pairs(lo, hi, ticks):
    return "".join(str((lo >> t & 1)+2*(hi >> t & 1)) for t in range(ticks))


def _rewind(word, ticks, clock):
    # The leftmost literal is at an odd site. Extend once to an even
    # site before applying the inverse over the alternating half-line.
    clock = (clock*(ticks//len(clock)+1))[:ticks]
    return _inverse("1"+word, ticks, clock)[1:]


def record(f, d, sign, scale):
    if sign not in meter.DELAY:
        raise ValueError("signed steps must be -1, 0 or 1")
    return dial.commands(meter.DELAY[sign])*(8*scale)+dial.record(f, d)


def layout(word, payload, program, script, *, ordinal=0, pos=0, close=False, scale=1):
    """Only tape lengths and the layout set the control start date."""
    if scale < 1:
        raise ValueError("scale must be positive")
    if close:
        program = [*program, (0, 0, 0)]
    x = dial.layout(word, payload, [], ordinal, pos)
    nominal = x.begin+(1752+3456*scale)*len(program)+1080
    guards = nominal//110+2
    delay = nominal+216*guards
    time = delay+144
    register = 200-time
    y = contact.launch(script).data
    y = _rewind(y, 42, _pairs(0x354AB28B4CD, 0xD4AAB4CCAA, 42))
    y = _rewind(y+bits(SEED, 49), 102,
                _pairs(0x9A59EAA6154B51A2F3E52D2A, 0x55651AE51ACCD1530A152B3F, 96))
    y = _rewind(y+bits(MASK, 120), delay, _pairs(*rays(SEAM, 12, 12), 12))
    bank = "".join(record(*e, scale) for e in reversed(program))
    data = (y+bits(SEAM, 24)+dial.commands("A")*guards+
            dial.commands("BPBMB")+bank+x.row.data[346:])
    start = register-24-len(y)
    assert start == -987-1152*len(script)-4*delay
    tick, pos = x.mark
    source = tick, pos-x.row.start+start+len(data)-len(x.row.data)
    return Board(Row(data, start, "10"), time, register, script, source)


def observe(board, *, flip=None, extra=0, backend="auto"):
    """Sample all ticks of the stationary probe through the final instruction."""
    edit = {None: None, "contact": (board.time, contact.CONTACT), "source": board.source}[flip]
    return contact.replay(board.row, board.script, time=board.time, extra=extra,
                          flip=edit, backend=backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("payload")
    parser.add_argument("script", help="H hold, F flip, 0 or 1 write, R read")
    parser.add_argument("program", type=meter.parse, nargs="*")
    parser.add_argument("--ordinal", type=int, default=0)
    parser.add_argument("--pos", type=int, default=0)
    parser.add_argument("--scale", type=int, default=1)
    parser.add_argument("--close", action="store_true", help="force a pure zero test with 00.")
    parser.add_argument("--flip", choices=["contact", "source"], help="edit one generated cell")
    args = parser.parse_args()
    x = layout(args.word, args.payload, args.program, args.script, ordinal=args.ordinal,
               pos=args.pos, close=args.close, scale=args.scale)
    z = observe(x, flip=args.flip)
    print(z.engine, "source", x.source, "contact", x.time, "bit", z.bit, "register", z.register)
    print("reports", *z.reports)
