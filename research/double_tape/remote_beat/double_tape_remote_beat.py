"""Small stationary detectors on the finite rewrite, debit and adder rows."""
import argparse
from typing import NamedTuple

from research.double_tape.remote.double_tape_remote import debit
from research.general.orbits.orbits import first


class Receiver(NamedTuple):
    site: int
    word: str
    vertical: bool
    earlier: int

    def scan(self, board, *, flip=None, backend="auto"):
        """Return the first match through the original receiver's date."""
        return first(board.row, self.word, board.date, backend, site=self.site,
                     vertical=self.vertical, flip=flip)[1]


SPATIAL = Receiver(6, "00100", False, 40)
SHORT = Receiver(8, "011101", True, 31)
RHYTHM = Receiver(6, "10101100", True, 18)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("x", type=int)
    p.add_argument("y", type=int)
    p.add_argument("--gap", type=int, default=0)
    p.add_argument("--zero", action="store_true")
    p.add_argument("--edit", action="store_true")
    p.add_argument("--all", action="store_true", help="scan all three detectors")
    args = p.parse_args()

    def plan(x, gap):
        return [(max(2, 2*((x.bit_length()+1)//2)), gap)]

    b, pin = debit(args.x, args.y, positive=not args.zero,
                   xplan=plan(args.x, 0), yplan=plan(args.y, args.gap))
    flip = pin if args.edit else None
    print("patch", b.row.start, len(b.row.data), "pin", pin, "edit", bool(flip), flush=True)
    for receiver in (SPATIAL, SHORT, RHYTHM) if args.all else (SHORT,):
        found = receiver.scan(b, flip=flip)
        print(receiver.word, "at", receiver.site, "first through", b.date, found, flush=True)
        expected = b.date-receiver.earlier if b.result(flip=flip) else None
        if found != expected:
            raise AssertionError((found, expected))


if __name__ == "__main__":
    main()
