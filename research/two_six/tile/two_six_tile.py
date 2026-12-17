"""Raw Rule 30 arithmetic on parallel base-six tiles.

The input bits at offsets 9, 2 and 0 are identical in all three
layouts. The clock stops after seven ticks. No output is written
back into the next input by this module.
"""
import argparse
from typing import NamedTuple

from research.two_six.overview.two_six import EXAMPLE, State, initial

FORWARD, BACKWARD, KEEP = 29736, 2322, 5168
LAYOUT = {"twice": FORWARD, "third": FORWARD, "triple": BACKWARD,
          "half": BACKWARD, "stay": KEEP}
TAPS = {"twice": (19, 7, 6), "third": (4, -8, -9), "triple": (16, 14, 15),
        "half": (1, -1, 0), "stay": (6, 2, 3)}
INPUT = (9, 2, 0)


class Patch(NamedTuple):
    start: int
    stop: int
    bits: int

    def at(self, site):
        if not self.start <= site < self.stop:
            raise IndexError("outside the valid cone")
        return (self.bits >> (site-self.start)) & 1

    def read(self, offsets, index):
        return sum(self.at(-15*index+j) << k for k, j in enumerate(offsets))

    def tick(self):
        b = self.bits
        # Removing the two outer sites discards every dependence on the exterior.
        return Patch(self.start+1, self.stop-1,
                     (b ^ ((b >> 1) | (b >> 2))) & ((1 << (self.stop-self.start-2))-1))

    def run(self, ticks):
        if ticks < 0 or 2*ticks >= self.stop-self.start:
            raise ValueError("invalid duration")
        p = self
        for _ in range(ticks):
            p = p.tick()
        return p


def word(layout, d):
    if not 0 <= d < 6:
        raise ValueError("invalid base-six digit")
    return layout | ((d & 1) << 9) | ((d & 2) << 1) | ((d & 4) >> 2)


def install(layout, digits):
    """Three extra high tiles and one extra low tile cover every output cone."""
    cells = 0
    for d in (0, *digits, 0, 0, 0):
        cells = (cells << 15) | word(layout, d)
    return Patch(-15*(len(digits)+2), 30, cells)


def operate(mode, digits):
    x = install(LAYOUT[mode], digits).run(7)
    return tuple(x.read(TAPS[mode], k) for k in range(len(digits)+1))


def flags(digits):
    x = install(FORWARD, digits)
    return x.run(1).at(10), x.run(6).at(5)


def panel(digits):
    """One blank-tail row holding the same digit string in the three layouts."""
    f, b, k = [install(code, digits) for code in (FORWARD, BACKWARD, KEEP)]
    span = f.stop-f.start
    return Patch(f.start, f.stop+2*span, f.bits | (b.bits << span) | (k.bits << (2*span)))


def collect(last, n, mode):
    span = (n+4)*15
    base = (FORWARD, BACKWARD, KEEP).index(LAYOUT[mode])*span
    taps = tuple(base+i for i in TAPS[mode])
    return tuple(last.read(taps, i) for i in range(n+1))


def cycle(table, record):
    """External control reads two flags, selects a lane, and collects raw outputs."""
    q, digits = record
    p = panel(digits)
    first = p.tick()
    sixth = first.run(5)
    last = sixth.tick()
    op, *args = table[q]
    if op == "halt":
        target, mode = q, "stay"
    elif op == "incX":
        target, mode = args[0], "twice"
    elif op == "incY":
        target, mode = args[0], "triple"
    elif op == "decX":
        target, mode = (args[0], "half") if first.at(10) else (args[1], "stay")
    elif op == "decY":
        target, mode = (args[0], "third") if sixth.at(5) else (args[1], "stay")
    else:
        raise ValueError("unknown instruction")
    return target, collect(last, len(digits), mode)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="?", default=2)
    parser.add_argument("y", type=int, nargs="?", default=1)
    args = parser.parse_args()
    _, digits = initial(EXAMPLE, State(0, args.x, args.y))
    print("input digits", *digits)
    print("positive X and Y", *flags(digits))
    board = panel(digits)
    print("row length", board.stop-board.start)
    last = board.run(7)
    for mode in TAPS:
        print(f"{mode:>6} at tick 7", *collect(last, len(digits), mode))


if __name__ == "__main__":
    main()
