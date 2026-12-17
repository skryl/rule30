"""A written place in Y selects signed arithmetic on X in the same orbit."""
from dataclasses import dataclass

from research.general.rule30.rule30 import Row
from research.two.five_maps.two_five_maps import codes
from research.two.renew_compare.two_renew_compare import program
from research.two.renew_sign.two_renew_sign import _bank, _layout, _traces


@dataclass(frozen=True)
class Chain:
    row: Row
    origin: int
    date: int
    turns: int
    k: int
    l: int

    @property
    def sign_y(self):
        return 13*self.turns+2, self.origin-6*self.turns+2

    @property
    def sign_x(self):
        t, j = self.sign_y
        return t+8+26*self.k, j-8-18*self.k

    def written(self, i):
        if i not in range(self.k):
            raise ValueError("digit outside the Y bank")
        t, j = self.sign_y
        return t+19+26*i, j-15-18*i


def install(a, b, phase_x, phase_y, x, y, *, k=None, l=None, backend="auto"):
    drive = program(a, b, phase_x, phase_y) + tuple(codes((4,)))
    first, second = _bank(y, k), _bank(x, l)
    row, origin, date = _layout(drive, (first, second), backend)
    return Chain(row, origin, date, len(drive), first[1], second[1])


def replay(board, *, flip=None):
    """Observe both banks in one cone, with at most one high-place edit."""
    selected = None if flip is None else board.written(flip)
    return _traces(board, ((board.sign_y, board.k), (board.sign_x, board.l)), selected)


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    for name in ("a", "b", "phase_x", "phase_y", "x", "y"):
        parser.add_argument(name, type=int)
    parser.add_argument("--k", type=int)
    parser.add_argument("--l", type=int)
    parser.add_argument("--flip", type=int)
    args = parser.parse_args()
    board = install(args.a, args.b, args.phase_x, args.phase_y,
                    args.x, args.y, k=args.k, l=args.l)
    y, x = replay(board, flip=args.flip)
    print("Y", y)
    print("X", x)
    print("Possible detector date", board.date)
