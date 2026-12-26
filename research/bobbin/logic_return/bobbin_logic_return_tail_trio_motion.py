"""A computed digit selects the continuing clock on a separate population."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_calls import execute
from research.bobbin.logic_return.bobbin_logic_return_tail import matches
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_dispatch import (
    BASE, INSIDE, Latch,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_feedback import REMOVE
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_schedule import (
    LEFT, RIGHT, TABLE,
)
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import control, single
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import PHASES, PLATE
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive

STRIPS = '3323331', '20'
START = '001243400', '000122224'
LEFT_HISTORY = '1120340', '0013223'
OPEN = '001114100222'
CLOSE = '201112222022111100011112'


def rows():
    """Rebuild the four high-label rows from the existing Gear plate."""
    data = [tuple(map(int, PLATE))]
    for p in PHASES[:3]:
        data.append(drive((p,), data[-1])[1])
    return tuple(''.join(map(str, w)) for w in data)


ROWS = rows()


def rotor(i):
    return ROWS[i]+ROWS[(i+3) % 4]+ROWS[(i+2) % 4]


class Motion(Latch):
    def __init__(self):
        super().__init__()
        self.once = len(self.items)
        self.items.append([self.text(single((j,))) for j in range(5)])

    def one_step(self, x, y, node):
        return self.pool.join(self.text(control((x,))), self.sub(node, self.once),
                              self.text(control((y,), True)))

    def ports(self):
        before, after = [], []
        for i in range(3):
            b = i == 0
            before.append(self.sub(self.one_step(4 if b else 0, 0, 0), self.first+i))
            text = self.text(rotor(1)) if b else 0
            after.append(self.sub(self.one_step(0, 4, text), self.first+i))
        west = self.pool.join(self.text(OPEN), *before, self.text(LEFT))
        east = self.pool.join(self.text(RIGHT), *after, self.text(CLOSE))
        return self.one_step(0, 1, west), self.one_step(1, 0, east)

    def setup_motion(self, x, n):
        a, b = self.program((TABLE, TABLE))
        c, d = self.program((REMOVE,))
        u, v = self.ports()
        front = self.pool.join(c, self.steer(BASE, INSIDE), self.text('20'),
                               self.steer(INSIDE, BASE), self.later(1, u))
        rear = self.pool.pair(self.later(1, v), d)
        counter = self.repeat(self.text('2'), n)
        return self.install_node(self.pool.join(self.units(x), a, self.later(2, front),
                                                counter, self.later(2, rear), b))


class Result(NamedTuple):
    operand: int
    counter: int
    sweeps: int
    bits: int
    commands: int
    final_highs: int
    peak_nodes: int


def replay(operand, counter, periods):
    if operand not in (3, 8) or min(counter, periods) < 0:
        raise ValueError('expected operand 3 or 8 and nonnegative counter and periods')
    raw, node = Motion().setup_motion(operand, counter)
    sweeps = 309+12*periods
    bits, elapsed, peak, raw, node = execute(raw, node, sweeps)
    if operand == 8:
        expected = (('2', counter), (rotor(1), 1))
    else:
        expected = (('1'*(4*periods)+'2', counter),)
    if not matches(raw, node, elapsed, expected, cursor=4):
        raise AssertionError('unexpected register, regulator or cursor')
    highs = sum(len(w)*n for w, n in expected)
    return Result(operand, counter, sweeps, bits, elapsed, highs, peak)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--operand', type=int, default=8, choices=(3, 8))
    parser.add_argument('--counter', type=int, default=13)
    parser.add_argument('--periods', type=int, default=3)
    args = parser.parse_args()
    print(replay(args.operand, args.counter, args.periods))
