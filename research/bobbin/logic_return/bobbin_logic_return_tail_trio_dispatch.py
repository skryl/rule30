"""Live two-way program dispatch from a bit retained across operand coalescence."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_calls import execute
from research.bobbin.logic_return.bobbin_logic_return_tail import matches
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_schedule import (
    HISTORIES, LEFT, QUIET, RIGHT, TABLE, UNIT, Store,
)

FINISH = ('0'*73+'44344411444413444441', QUIET, QUIET)
INSIDE = ('0'*73+'44344414444412444441', QUIET, QUIET)
BASE = (QUIET,)*3
WEST = ('3331', '0')
EAST = ('332', '2')
WIRE = ('1000010', '3000010')
FROM = '3400010'+QUIET
TO = '3010011'+QUIET
TOWARD = '333333102334122221143100300003431143322'
AWAY = '22002220042311103434033300011001122211100331100332223'
TRIPLE = (TABLE[1], TABLE[1], TABLE[2])


class Latch(Store):
    def steer(self, x, y, v=0):
        arms = [self.sub(self.convert(x[i], y[i], v), self.first+i) for i in range(3)]
        return self.pool.join(self.text(RIGHT), *arms, self.text(LEFT))

    def choose(self, f, g):
        arms = [self.sub(self.convert(QUIET, QUIET, x), self.first+i)
                for i, x in enumerate((f, f, g))]
        return self.pool.join(self.text(TOWARD), *arms, self.text(AWAY))

    def swap(self, f, g):
        store = self.steer(INSIDE, INSIDE, self.choose(f, g))
        mode = HISTORIES[1]+QUIET
        begin = self.convert(mode, FROM, 0)
        end = self.convert(TO, mode, 0)
        return self.pool.join(self.later(1, begin), self.steer(BASE, FINISH),
                              self.text(WEST[1]), store, self.text(EAST[1]),
                              self.steer(FINISH, BASE), self.later(1, end))

    def controller(self):
        left, right = self.program((TABLE, TABLE))
        first = self.pool.pair(*self.program((TABLE,)))
        second = self.pool.pair(*self.program((TRIPLE,)))
        return self.pool.join(left, self.swap(first, second), right)

    def seed(self, n):
        return self.install_node(self.pool.pair(self.units(n), self.controller()))


class Result(NamedTuple):
    operands: tuple
    sweeps: int
    bits: int
    commands: int
    peak_nodes: int


def replay(n):
    raw, node = Latch().seed(n)
    bits, elapsed, peak, raw, node = execute(raw, node, 300)
    # Derive the comparison result after the whole run.
    if n >= 128 and n % 375 == 128:
        k = n//375
        y = 36*k+13
    elif n >= 81 and n % 250 == 81:
        k = n//250
        y = 54*k+21
    else:
        raise ValueError('expected an operand of form 375*k+128 or 250*k+81')
    if not matches(raw, node, elapsed, ((UNIT, y),), cursor=0):
        raise AssertionError('unexpected output or cursor')
    return Result((n, 150*k+51, 90*k+33, y), 300, bits, elapsed, peak)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--operand', type=int, default=128)
    print(replay(parser.parse_args().operand))
