"""The charged strip survives decoding and steers its newly computed population."""
from argparse import ArgumentParser

from research.bobbin.logic_return.bobbin_logic_return_calls import execute
from research.bobbin.logic_return.bobbin_logic_return_tail import matches
from research.bobbin.logic_return.bobbin_logic_return_tail_factor import Op
from research.bobbin.logic_return.bobbin_logic_return_tail_trio import (
    ENTER, LEAVE, SOURCE, SINK, suffixes,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_motion import (
    Motion, Result, rotor,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_schedule import (
    LEFT, RIGHT,
)

CHARGE = '023444441'
RESET = '30'
ROUND = CHARGE+RESET
LATCH = ROUND+'00'+CHARGE, ROUND+ROUND
INSIDE = '1443300', '0101002'
OUTSIDE = '11143400', '00112222'
BEFORE = '22121122110000200111'
BEHIND = '011142111012221100002222'
WARM = '4'*36
BASE = '0'*293
SAMPLE = (Op(1, 0, 1, 8), Op(1, 0, 1, 8), Op(8, 1, 0, 0))


class Echo(Motion):
    def echo_ports(self):
        front = self.convert('00', '00', self.text(RIGHT+BEFORE))
        arms = []
        for i in range(3):
            v = self.text(rotor(1)) if i == 0 else 0
            a = self.convert('20' if i == 0 else '00', '04', v)
            arms.append(self.sub(a, self.first+i))
        rear = self.one_step(0, 0, self.pool.join(self.text(BEHIND), *arms, self.text(LEFT)))
        return (self.convert(LEAVE[0], WARM, front),
                self.convert(WARM, ENTER[0][1:]+'0', rear))

    def loader(self):
        a, b = self.echo_ports()
        left, right = [self.left], []
        for i, path in enumerate(suffixes(SAMPLE)):
            arm = self.pool.pair(self.units(SAMPLE[i].add), a)
            u = self.convert(SOURCE[i]+path, BASE, arm)
            v = self.convert(BASE, SINK[i]+path+'0', b)
            left.append(self.sub(u, self.first+i))
            right.append(self.sub(v, self.first+i))
        windows = tuple('0'*271+LATCH[i == 1] for i in range(3))
        field = self.pool.join(self.text(LEFT), self.steer((BASE,)*3, windows),
                               self.text('20'), self.steer(windows, (BASE,)*3), self.text(RIGHT))
        return self.pool.join(*left, field, *right, self.right)

    def setup_echo(self, x):
        return self.install_node(self.pool.pair(self.units(x), self.loader()))


def replay(operand, periods):
    x, r = divmod(operand, 5)
    if x < 0 or r not in (1, 3) or periods < 0:
        raise ValueError('expected a nonnegative operand ending in 1 or 3 and nonnegative periods')
    raw, node = Echo().setup_echo(operand)
    sweeps = 346+12*periods
    bits, elapsed, peak, raw, node = execute(raw, node, sweeps)
    n = 2*x+1
    if r == 1:
        expected = (('2', n), (rotor(1), 1))
    else:
        expected = (('1'*(4*periods)+'2', n),)
    if not matches(raw, node, elapsed, expected, cursor=4):
        raise AssertionError('unexpected register, regulator or cursor')
    highs = sum(len(w)*m for w, m in expected)
    return Result(operand, n, sweeps, bits, elapsed, highs, peak)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--operand', type=int, default=31)
    parser.add_argument('--periods', type=int, default=3)
    args = parser.parse_args()
    print(replay(args.operand, args.periods))
