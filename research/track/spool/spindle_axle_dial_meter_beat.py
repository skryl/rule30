"""A recurring two-bit counter clocked by the number of signed charges."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.track.spool import spindle_axle_dial_meter as meter
from research.track.spool import spindle_axle_dial_meter_fold as fold

PRELOAD = (0x1516F5A1F9296, 0x1516F5A1FAF31, 0x1516F5A1F9297, 0x1516F5A1FAF30)
EDITS = {"low": (0, 1), "high": (0, 0), "release": (42, 3), "write": (45, 0)}


class Visit(NamedTuple):
    tick: int
    normalized: int
    initial: int
    packet: int
    marker: int
    read_low: int
    stop: int
    output: int


def layout(word, payload, program, register, *, ordinal=0, pos=0, close=False):
    if register not in range(4):
        raise ValueError("register must be 0, 1, 2 or 3")
    if close:
        program = [*program, (0, 0, 0)]
    return fold.install(word, payload, program, 52, PRELOAD[register], ordinal=ordinal, pos=pos)


def observe(board, *, backend="auto", edit=None, visit=0):
    """Observe the whole register and marker through the actual release.

    The normalized word locates contact for both payloads. The optional
    edit takes place after all reads on its tick.
    """
    windows = []
    for k in range(board.count+1):
        t = board.start+6144*k+102
        for dt, ray, width in [(-102, 196, 16), (-90, 196, 16), (0, 0, 2),
                               (0, 52, 16), (35, 1, 16), (41, 1, 1), (42, 3, 1),
                               (44, 1, 1), (45, 0, 1)]:
            windows.append((t+dt, t+dt+ray, width))
    flip = None
    if edit:
        dt, ray = EDITS[edit]
        t = board.start+6144*visit+102+dt
        flip = t, t+ray
    engine, data = sample(board.row, windows, backend, flip=flip)
    visits = []
    for k in range(board.count+1):
        a, b, state, q, word, read, stop, low, high = (
            int(w[::-1], 2) for w in data[9*k:9*k+9])
        visits.append(Visit(board.start+6144*k+102, q, 2*(state & 1)+(state >> 1),
                            word, word >> 15, read, stop, 2*high+low))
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
    parser.add_argument("--register", type=int, default=0)
    parser.add_argument("--ordinal", type=int, default=0)
    parser.add_argument("--pos", type=int, default=0)
    parser.add_argument("--close", action="store_true", help="append 00. for forced negation")
    parser.add_argument("--flip", choices=EDITS, help="edit one generated bit")
    parser.add_argument("--visit", type=int, default=0, help="zero-based visit to edit")
    args = parser.parse_args()
    x = layout(args.word, args.payload, args.program, args.register, ordinal=args.ordinal,
               pos=args.pos, close=args.close)
    engine, value, visits = observe(x, edit=args.flip, visit=args.visit)
    print(engine, "sum", len(visits)-1, "final bit", value)
    for i, z in enumerate(visits):
        print(i, "tick", z.tick, "initial", z.initial, "packet", hex(z.packet),
              "marker", z.marker, "low", z.read_low, "stop", z.stop, "output", z.output)
