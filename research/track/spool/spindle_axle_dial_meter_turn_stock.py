"""Let a real signed eight-phase source drive an already running gate."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.lamp_stop import borrow_toggle_contact as contact
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial as dial
from research.track.spool import spindle_axle_dial_meter as meter
from research.track.spool import spindle_axle_dial_meter_turn as turn
from research.track.spool.spindle_axle_dial_meter_guard import _rewind, bits, record
from research.track.spool.spindle_axle_dial_meter_pads import PAD, Release

UPPER = 0x1C40710FC43F1C43F10FC43634648B8C5A2D126DCB988DA7


class Board(NamedTuple):
    row: Row
    script: str
    mark: tuple[int, int]
    lead: int
    align: int


def layout(x, y, word, payload, program, script="R", *, ordinal=0, pos=0):
    if x not in (0, 1) or y not in (0, 1):
        raise ValueError("expected two control bits")
    src = dial.layout(word, payload, [], ordinal, pos)
    nominal = src.begin+(1752+3456*128)*len(program)+1080
    assert nominal % 12 == 0
    lead = (nominal//12+17+1023)//1024
    align = 1024*lead-(nominal//12+17)
    bank = "".join(record(*e, 128) for e in reversed(program))
    east = (bits(UPPER, 192)+bits(PAD, 20)*align+dial.commands("A")+
            dial.commands("BPBMB")+bank+src.row.data[346:])
    right = _rewind(east, 1, "0")[3:]
    assert right.startswith("1")
    west = turn.lower(script)
    row = Row(west+str(int(y))+str(int(x))+right, 7-len(west), "10")
    time, site = src.mark
    mark = time+1, site-src.row.start+10+len(east)-len(src.row.data)
    return Board(row, script, mark, lead, align)


def observe(board, *, flip=None, backend="auto"):
    """Sample all guaranteed visits through the first data-dependent poll."""
    edit = {None: None, "mode": (1, 7), "source": board.mark}[flip]
    if edit and edit[0] < 1+contact.DELAY+288*len(board.script)+1:
        controller_edit = edit
    else:
        controller_edit = None
    alarm = contact.replay(board.row, board.script, time=1, backend=backend,
                           flip=controller_edit)
    windows = [(*board.mark, 1)]
    windows += [(turn.FIRST+turn.STRIDE*k, 161+turn.STRIDE*k, 5)
                for k in range(board.lead+1)]
    _, data = sample(board.row, windows, backend=backend, flip=edit)
    visits = [Release(t, int(u[4]), int(u[2]), int(u[:2]+u[3], 2))
              for (t, _, _), u in zip(windows[1:], data[1:], strict=True)]
    return alarm, int(data[0]), visits


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("x", type=int)
    cli.add_argument("y", type=int)
    cli.add_argument("word")
    cli.add_argument("payload")
    cli.add_argument("program", type=meter.parse, nargs="*")
    cli.add_argument("--script", default="R")
    cli.add_argument("--flip", choices=["mode", "source"])
    args = cli.parse_args()
    b = layout(args.x, args.y, args.word, args.payload, args.program, args.script)
    result, mark, visits = observe(b, flip=args.flip)
    print(result.engine, "NOR", result.bit, "reports", result.reports)
    print("source", b.mark, mark, "lead", b.lead, "pads", b.align)
    print("first", visits[0], "poll", visits[-1])
