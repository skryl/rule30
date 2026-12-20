"""A regenerating zero branch and a seven-plus-forty sweep decrement."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder, steerer
from research.bobbin.logic_return.bobbin_logic_return_program import Compiler, replay, units

UNIT = '22000021223'
ROUTE = '4124444444111212444312343304444444444330'
ZEROS = '0'*40


class Latch(Compiler):
    def __init__(self):
        super().__init__()
        self.key = steerer(self.pool)

    def part(self, early, p, q, s, t, node):
        out = self.convert(s, t, node)
        if early:
            return self.key(self.key(out, 0, p, q), 1)
        return self.key(out, 2, p, q)

    def controller(self, side, successor):
        """Specify all control words before providing either counter."""
        f, m, b = successor
        if side == 'x':
            return (self.part(False, 1, 3, ZEROS, ROUTE, f), self.text(UNIT),
                    self.part(True, 3, 4, ROUTE, ZEROS, m), self.text('2'),
                    self.part(True, 4, 0, ZEROS, ZEROS, b))
        if side == 'y':
            return (self.part(False, 1, 4, ZEROS, ZEROS, f), self.text('1'),
                    self.part(False, 4, 3, ZEROS, ROUTE, m), self.text(UNIT),
                    self.part(True, 3, 0, ROUTE, ZEROS, b))
        raise ValueError('choose x or y')

    def load(self, frame, x, y):
        if min(x, y) < 0:
            raise ValueError('expected nonnegative counters')
        f, u, m, v, b = frame
        p = self.pool
        root = p.join(f, p.copies(u, units(x)), m, p.copies(v, units(y)), b)
        binary, _, encode = binary_encoder(p)
        return binary, encode(root)


def identical(a, i, b, j):
    """Compare the full binary DAG including its decomposition into slots."""
    @cache
    def same(x, y):
        if min(x, y) < 3:
            return x == y
        u, v = a.nodes[x]
        r, s = b.nodes[y]
        return same(u, r) and same(v, s)
    return same(i, j)


class Report(NamedTuple):
    side: str
    x: int
    y: int
    length: int
    commands: int
    sweeps: int
    state: str


def run(side, x, y):
    machine = Latch()
    quit_program = machine.program((), 0)
    frame = machine.controller(side, quit_program)
    raw, node = machine.load(frame, x, y)
    if (x if side == 'x' else y) == 0:
        size = raw.length[node]
        a, u = raw.sweep(node, 0)
        b, v = a.sweep(u, size % 5)
        if (size+a.length[u]) % 5 or not identical(raw, node, b, v):
            raise AssertionError('zero branch failed to reconstruct the input')
        return Report(side, x, y, size, size+a.length[u], 2, 'returned')
    result = replay(raw, node, 97)
    if result.highs or result.cursor:
        raise AssertionError('positive branch failed to clear the counters')
    return Report(side, x, y, result.length, result.commands, 97, 'no highs')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--side', choices=('x', 'y'), default='x')
    parser.add_argument('--x', type=int, default=2)
    parser.add_argument('--y', type=int, default=3)
    args = parser.parse_args()
    print(run(args.side, args.x, args.y))


if __name__ == '__main__':
    main()
