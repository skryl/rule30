"""A fixed 64-site detector for a finite list of remote command rewrites."""
from dataclasses import dataclass

from research.double_tape.overview.double_tape import _stock
from research.double_tape_pent.overview.double_tape_pent import INITIAL
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row
from research.two.five_velocity.two_five_velocity import _load

WEST = _stock(-101, 101)[::-1]
WORD = _stock(-60, 60) + "1011"


@dataclass(frozen=True)
class Board:
    row: Row
    duration: int
    turns: int

    @property
    def station(self):
        """Initial site carrying the five-state zero flag."""
        return 65 + 120*self.turns

    @property
    def date(self):
        return self.duration + 78 + 820*self.turns

    def first(self, *, backend="auto", flip=None):
        """Inspect every detector window up through the possible first arrival."""
        return first(self.row, WORD, self.date, backend, site=-60, flip=flip)[1]

    def result(self, *, backend="auto", flip=None):
        bits = sample(self.row, [(self.duration, self.station, 2)], backend, flip=flip)[1][0]
        if bits not in ("01", "11"):
            raise AssertionError("missing terminal guard")
        return bits == "01"


def patch(program, state=0, *, backend="auto"):
    """Compile certified Pass objects with arbitrary gap and payload sizes.

    The work area is translated using durations alone. No detector or
    arithmetic simulation is used to construct the input.
    """
    program = tuple(program)
    if state not in range(5):
        raise ValueError("expected a five-state opening")
    t = sum(p.period for p in program)
    m = 20+t//4
    cut = 10*t+715-101*(28+(35*t+100)//101)
    # Each inverse adds its exact duration to the available window.
    depth = -cut-t-156
    tape = _load(_stock(-depth-13, depth), backend)
    for p in reversed(program):
        tape = p.load(tape, backend)
    if len(tape) != -cut:
        raise AssertionError("incorrect lower window")
    data = tape + f"{INITIAL[state]:046b}"[::-1]
    return Board(Row(data, cut+65+120*m, WEST), t, m)



def debit(x, y, *, positive=True, xplan=None, yplan=None, backend="auto"):
    """Return the board and the (tick, site) of the command rewritten by X."""
    from research.double_tape_pent.debit.double_tape_pent_debit import bank
    xs = bank(x, xplan)
    ys = bank(y, yplan, digit=positive)
    board = patch(xs + ys, backend=backend)
    contact = sum(p.period for p in xs)+ys[0].date
    return board, (contact, board.station-1-ys[0].distance)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--gap", type=int, default=0, help="distance to the first Y command")
    parser.add_argument("--zero", action="store_true", help="debit Y on zero X")
    parser.add_argument("--edit", action="store_true", help="flip the rewritten command")
    parser.add_argument("--scan", action="store_true", help="scan every tick through the possible first hit")
    args = parser.parse_args()

    def plan(v, gap):
        return [(max(2, 2*((v.bit_length()+1)//2)), gap)]

    board, pin = debit(args.x, args.y, positive=not args.zero,
                       xplan=plan(args.x, 0), yplan=plan(args.y, args.gap))
    flip = pin if args.edit else None
    print("patch", board.row.start, len(board.row.data), "command", pin)
    print("terminal zero", board.result(flip=flip), "possible arrival", board.date)
    if args.scan:
        print("first hit through arrival", board.first(flip=flip))
