"""A 17-to-57 growth event controls the next five-rule source program."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import control, single

from research.bobbin.logic_return.bobbin_logic_return_calls import execute
from research.bobbin.logic_return.bobbin_logic_return_tail import matches
from research.bobbin.logic_return.bobbin_logic_return_tail_factor import Op
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_dispatch import (
    BASE, EAST, FINISH, Latch, WEST,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_schedule import TABLE

COLD = '22222022202020200'
HOT = '332333133233343313323334334334331332332334333433343313331'
PATH = ('0211403341410311000', '0220333212021140100')
READOUT = ('1113300', '2220100')
AIM = ('01303220300', '43320011231')
RESTORE = '220331134143111000021223'
REMOVE = (Op(0, 0, 0, 0), Op(0, 0, 0, 0), TABLE[2])


class Feedback(Latch):
    def reader(self, f, g):
        arms = []
        for i in range(3):
            b = int(i == 2)
            node = self.convert(AIM[b], PATH[b][9:]+'0', (f, g)[b])
            arms.append(self.sub(node, self.first+i))
        word = self.pool.join(self.text('0'), *arms, self.text(RESTORE))
        # The general converter handles two sweeps and up. This first
        # sweep uses Drift.single on each high label independently.
        i = len(self.items)
        self.items.append([self.text(single((j,))) for j in range(5)])
        return self.pool.join(self.text(control((0,))), self.sub(word, i),
                              self.text(control((2,), True)))

    def driver(self, f, g):
        a, b = self.program((REMOVE,))
        return (self.pool.pair(a, self.steer(BASE, FINISH)),
                self.pool.join(self.steer(FINISH, BASE), self.later(1, self.reader(f, g)), b))

    def setup_event(self, n, tables, f, g):
        a, b = self.program(tables)
        x, y = self.driver(self.text(f), self.text(g))
        marker = self.text(WEST[1]+COLD+EAST[1])
        return self.install_node(self.pool.join(self.units(n), a, self.later(len(tables), x),
                                                marker, self.later(len(tables), y), b))


class Result(NamedTuple):
    operand: int
    output: str
    sweeps: int
    bits: int
    commands: int
    peak_nodes: int


def replay(n, f='213', g='0011'):
    if n not in (3, 8):
        raise ValueError('choose 3 or 8')
    raw, node = Feedback().setup_event(n, (TABLE, TABLE), f, g)
    bits, elapsed, peak, raw, node = execute(raw, node, 319)
    output = g if n == 8 else f
    if not matches(raw, node, elapsed, ((output, 1),), cursor=0):
        raise AssertionError('unexpected handoff or cursor')
    return Result(n, output, 319, bits, elapsed, peak)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--operand', type=int, default=8, choices=(3, 8))
    print(replay(parser.parse_args().operand))
