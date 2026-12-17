"""Stationary detections during ordinary 9170-tick arithmetic bytes."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview.compass import stock
from research.double_tape.overview.double_tape import _natural
from research.double_tape.quad.double_tape_quad import INITIAL, tape
from research.double_tape.quad_arithmetic.double_tape_quad_arithmetic import bank, observe
from research.double_tape.quad_report.double_tape_quad_report import QUAD, _extend
from research.double_tape.three_report.double_tape_three_report import WEST, cut
from research.general.orbits.orbits import cone
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row

EXPANDED = (341011363018, 428881224906, 11116881098, 230849914058)
LENGTH = (41, 42, 37, 41)
SITE = -5335
PERIOD = 9170
OFFSET = 1612


@lru_cache(maxsize=4)
def detector(q):
    if q not in range(4):
        raise ValueError("invalid station label")
    return "".join(str(stock(j)) for j in range(-4660, -71)) + f"{EXPANDED[q]:0{LENGTH[q]}b}"[::-1]


@lru_cache(maxsize=6)
def _lower(program, backend):
    """No reporting or waiting commands. Close only after the last byte."""
    inner = tape(tuple(b.loop() for b in program) + (QUAD.closing,), backend)
    return _extend(inner, INITIAL[0], backend)


@dataclass(frozen=True)
class Installation:
    row: Row
    erase: int

    def events(self, through=None, *, flip=None):
        """Check all four complete patterns on every tick of the cone."""
        if through is None:
            through = self.erase + 404
        _natural(through)
        width = 4589 + max(LENGTH)
        if flip is not None:
            t, j = flip
            _natural(t)
            if t > through or not SITE-through+t <= j < SITE+width+through-t:
                raise ValueError("edit outside the cone")
        checks = tuple(((1 << len(detector(q))) - 1, packed(detector(q))) for q in range(4))
        x = packed(cone(self.row, SITE-through, SITE+width+through))
        events = []
        for t in range(through+1):
            if flip is not None and flip[0] == t:
                x ^= 1 << (flip[1] - SITE + through - t)
            word = x >> (through-t)
            for q, (mask, goal) in enumerate(checks):
                if word & mask == goal:
                    events.append((t, q))
            x ^= (x >> 1) | (x >> 2)
        return events


def job(x, y, *, size_x=None, size_y=None, state=3, edit=None, backend="auto"):
    if type(state) is not int or state not in range(4):
        raise ValueError("invalid station state")
    left = bank("initial", x, size_x)
    program = left + bank("relay", y, size_y)
    if edit is not None and (x != 2 or state != 3 or edit[0] not in range(8*len(left))
                             or edit[1] not in (1, 2, 3)):
        raise ValueError("edit one of three X writes with X = 2 and entry state 3")
    lower = _lower(program, backend)
    data = lower + f"{INITIAL[state]:035b}"[::-1]
    row = Row(data, -2-len(lower), WEST, "0")
    part = Installation(row, PERIOD*len(program)+3330)
    if row.start != cut(part.erase):
        raise AssertionError("incorrect stock cut")
    ticks = tuple(PERIOD*i for i in range(len(program)))
    return part, observe(row, program, ticks, len(left), state, edit, backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="?", default=2)
    parser.add_argument("y", type=int, nargs="?", default=1)
    parser.add_argument("--size-x", type=int)
    parser.add_argument("--size-y", type=int)
    parser.add_argument("--edit", type=int, nargs=2, metavar=("BIT", "WRITE"))
    args = parser.parse_args()
    part, trace = job(args.x, args.y, size_x=args.size_x, size_y=args.size_y, edit=args.edit)
    print("Station returns", [r.after for r in trace.x + trace.y])
    print("Edit", trace.flip)
    print("Detector events", part.events(flip=trace.flip))
