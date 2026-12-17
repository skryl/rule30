"""Two successive counter operations on a single finite Rule 30 row.

The low bit of a packed word is the leftmost represented site. Set the
physical origin at the initial command. The lower body and command
together occupy [-16*(k+1+l), 1]. No stores occur during ordinary replay.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_tape.overview.double_tape import _natural
from research.double_tape.cascade.double_tape_cascade import aim, digits, scan, word
from research.general.packets.relay import evolve

# Indexed by next0 + 2*next1 + 4*emit0 + 8*emit1.
GATES = (352, 1809, 98, 107, 316, 31277, 1590, 55,
         136, 6025, 25746, 163, 708, 5853, 6126, 719)
LINK = GATES[9]


def load(words, initial=1):
    """A triangular preimage below a free command and a fixed guard."""
    if initial not in (0, 1):
        raise ValueError("expected a command bit")
    body = width = 0
    for w in reversed(words):
        if not 0 <= w < 1 << 16:
            raise ValueError("expected a 16-bit word")
        body = (w << width) | aim(body, width, w, 8)
        width += 16
    return body | ((initial+2) << width)


def width(n):
    _natural(n)
    return max(1, (n.bit_length()+1)//2)


def code(n, credit, places):
    return 4**places-1-n if credit else n


@dataclass(frozen=True)
class Result:
    inputs: tuple[int, int]
    outputs: tuple[int, int]
    borrow: int       # X terminal, before any optional edit
    report: int       # copy of X terminal at the bridge exit
    command: int      # enable Y
    rejected: int     # active Y debit with empty Y

    @property
    def exit(self):
        return "skip" if self.report else "empty" if self.rejected else "paid"


@dataclass(frozen=True)
class Board:
    bits: int
    k: int
    l: int
    credit: bool

    @property
    def ticks(self):
        return 8*(self.k+1+self.l)

    def read(self, *, flip=False):
        """Decode by sampling Rule 30. No initial counter value is supplied."""
        top = 16*(self.l+1)
        x = scan(self.bits >> top, self.k)
        row = evolve(self.bits, 8*self.k)
        assert (row >> top) & 1 == x.signals[-1]
        if flip:
            row ^= 1 << top
        row = evolve(row, 8)
        y = scan(row, self.l)
        return Result((x.before, code(y.before, self.credit, self.l)),
                      (0 if x.signals[-1] else x.after,
                       0 if y.signals[-1] else code(y.after, self.credit, self.l)),
                      x.signals[-1], row >> (16*self.l+4) & 1,
                      y.signals[0], y.signals[-1])


def install(x, y, *, credit=False, k=None, l=None):
    """DECJZ X, then on success INC Y (credit) or DECJZ Y (debit)."""
    _natural(x, y)
    k = width(x) if k is None else k
    l = width(y+credit) if l is None else l
    _natural(k, l)
    if y+credit >= 4**l:
        raise ValueError("Y bank too narrow for the operation")
    a = [word(d) for d in digits(x, k)]
    b = [word(d) for d in digits(code(y, credit, l), l)]
    return Board(load([*a, LINK, *b]), k, l, credit)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("x", type=int)
    p.add_argument("y", type=int)
    p.add_argument("--credit", action="store_true", help="increment Y on a successful X debit")
    p.add_argument("--flip", action="store_true", help="reverse X's raw terminal before the bridge")
    a = p.parse_args()
    board = install(a.x, a.y, credit=a.credit)
    v = board.read(flip=a.flip)
    print(f"initial cells {-2*board.ticks}..1 = {board.bits:#x} (low bit first)")
    print(f"tick {8*board.k}, site {-8*board.k}, X borrow {v.borrow} before optional flip")
    print(f"tick {8*board.k+8}, report {v.report}, Y command {v.command}")
    print(f"tick {board.ticks}, site {-board.ticks}, Y rejected {v.rejected}")
    print(f"{v.inputs} -> {v.outputs}, exit {v.exit}")
