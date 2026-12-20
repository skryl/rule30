"""Generate the parity trit and conditional decrement on an ordinary Rule 30 row."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.track.spool import spindle_axle_dial_meter as meter
from research.track.spool import spindle_axle_dial_meter_fold as fold

PRELOAD = 0x18E9E164
EDITS = {"enable": (0, 40), "data": (16, 13), "strobe": (16, 16),
         "borrow": (24, 4), "high": (27, 0)}


class Visit(NamedTuple):
    tick: int
    normalized: int
    packet: int
    stored: int
    active: int
    gate: int
    borrow: int
    result: int


def layout(word, payload, program, *, ordinal=0, pos=0, close=False):
    if close:
        program = [*program, (0, 0, 0)]
    return fold.install(word, payload, program, 32, PRELOAD, ordinal=ordinal, pos=pos)


def observe(board, *, backend="auto", edit=None, visit=0):
    """Find the actual release by its marker. The schedule uses only list length.

    An optional one-cell edit is applied immediately after sampling the
    specified visit and tick. For edits to the control inputs, only the
    immediate downstream effects are specified.
    """
    windows = []
    for k in range(board.count+1):
        t = board.start+6144*k+102
        for dt, ray, width in [(-102, 176, 16), (-90, 176, 16), (0, 32, 16),
                               (16, 0, 17), (18, 12, 1), (23, 7, 1),
                               (24, 4, 1), (27, 0, 1)]:
            windows.append((t+dt, t+dt+ray, width))
    flip = None
    if edit:
        dt, ray = EDITS[edit]
        t = board.start+6144*visit+102+dt
        flip = t, t+ray
    engine, data = sample(board.row, windows, backend, flip=flip)
    visits = []
    for k in range(board.count+1):
        a, b, q, word, gate, low, borrow, high = (
            int(w[::-1], 2) for w in data[8*k:8*k+8])
        stored = 2*(word & 1)+(word >> 9 & 1)
        visits.append(Visit(board.start+6144*k+102, q, word >> 1, stored,
                            word >> 16, gate, borrow, 2*high+low))
        if q != fold.IDLE:
            value = 1-fold.Q.index(q)
            assert (a, b)[value] == fold.Q2
            return engine, value, visits
    raise ValueError("no marker within the list-length bound (negative sum?)")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("payload")
    parser.add_argument("program", type=meter.parse, nargs="*")
    parser.add_argument("--ordinal", type=int, default=0)
    parser.add_argument("--pos", type=int, default=0)
    parser.add_argument("--close", action="store_true", help="append 00. to force activation")
    parser.add_argument("--flip", choices=EDITS, help="edit one generated bit")
    parser.add_argument("--visit", type=int, default=0, help="zero-based visit to edit")
    args = parser.parse_args()
    x = layout(args.word, args.payload, args.program, ordinal=args.ordinal,
               pos=args.pos, close=args.close)
    engine, value, visits = observe(x, edit=args.flip, visit=args.visit)
    print(engine, "sum", len(visits)-1, "final bit", value)
    for i, z in enumerate(visits):
        print(i, "tick", z.tick, "normalized", hex(z.normalized),
              "packet", hex(z.packet), "stored", z.stored, "active", z.active,
              "gate", z.gate, "borrow", z.borrow, "result", z.result)
