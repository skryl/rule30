"""Move a run-generated quotient digit to the west slot of a later Rule 30 command."""
from dataclasses import dataclass
from typing import NamedTuple

from research.compass.overview.compass import stock
from research.double_tape_pent.overview.double_tape_pent import EXPAND, _dense, _stock, install, tape
from research.double_tape_pent.radix.double_tape_pent_radix import Pass
from research.double_tape.remote.double_tape_remote import patch
from research.general.orbits.orbits import sample
from research.general.packets.relay import evolve, packed
from research.two_feedback.five.two_feedback_five import PACKETS
from research.watch_head.fork.watch_head_fork import undo


SOURCE = Pass(1)
GUIDE = 15732
CODES = (88362, 370028)


@dataclass(frozen=True)
class Intake:
    delay: int = 0

    def __post_init__(self):
        if type(self.delay) is not int or self.delay < 0:
            raise ValueError("expected a nonnegative delay")

    @property
    def period(self):
        return 3048+11*self.delay

    def slot(self, tick=0, station=-2):
        return tick+9+self.delay, station-6-self.delay

    def load(self, target="", backend="auto"):
        # Common stock and receiving commands. Leave the high operand site out.
        d = 175+self.delay
        edge, stock_row = _stock(d)
        stock_row += "".join(str(stock(i)) for i in range(-71, -61))+"0111011"
        if target:
            stock_row = undo(808+10*d, target, edge, backend)+stock_row
        controls = _dense(CODES+EXPAND, stock_row, backend)
        high = f"{evolve(GUIDE, 9):015b}"[::-1]
        lower = undo(9, controls[:-1]+high, "0", backend)
        if self.delay:
            lower = undo(self.delay, lower, "0", backend)+"0"*(2*self.delay)
        if len(lower) != self.period+len(target):
            raise AssertionError("incorrect lower width")
        return lower


class Reading(NamedTuple):
    source: int
    returned: int
    operand: int
    read: int
    packet: int
    result: int


def replay(initial, delay=0, *, backend="auto", edit=None, left="0", right="0"):
    """The source command, receiving guide and return commands are all fixed."""
    if initial not in (0, 1):
        raise ValueError("expected a bit")
    p = Intake(delay)
    lower = tape((SOURCE, p), backend)
    row = install(lower, 4*initial, left, right)
    t, j = p.slot(SOURCE.period)
    end = SOURCE.period+p.period
    choices = {None: [], "source": [SOURCE.contact()], "slot": [(t, j)]}
    if edit not in choices:
        raise ValueError("unknown edit site")
    windows = [(551, -259, 1), (SOURCE.period, -2, 2), (t, j-18, 22),
               (t+1, j+1, 1), (t+26, j-11, 8), (end, -2, 2)]
    _, words = sample(row, windows, backend, flips=choices[edit])
    source, returned, raw, read, packet, result = words
    if raw[-3:] != "011" or packed(raw[:18]) != CODES[0]:
        raise AssertionError("incorrect operand guard or receiver word")
    if returned[1] != "1" or result[1] != "1":
        raise AssertionError("missing station guard")
    return Reading(int(source), int(returned[0]), 1-int(raw[18]), int(read),
                   PACKETS.index(packed(packet)), int(result[0]))


def alarm(initial, delay=0, *, backend="auto"):
    """One fixed terminal detector. The two edits are optional interventions."""
    if initial not in (0, 1):
        raise ValueError("expected a bit")
    p = Intake(delay)
    board = patch((SOURCE, p), 4*initial, backend=backend)
    return board, {"source": SOURCE.contact(station=board.station),
                   "slot": p.slot(SOURCE.period, board.station)}


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("initial", type=int, choices=(0, 1))
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--edit", choices=("source", "slot"))
    parser.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    print(replay(args.initial, args.delay, edit=args.edit))
    if args.scan:
        board, changes = alarm(args.initial, args.delay)
        print("possible first arrival", board.date)
        print("first hit", board.first(flip=changes.get(args.edit)))
