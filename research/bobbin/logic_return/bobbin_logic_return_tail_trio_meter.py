"""Run a finite meter and its chosen continuing clock on the original binary FIFO."""
from argparse import ArgumentParser

from research.bobbin.logic_return.bobbin_logic_return_calls import execute
from research.bobbin.logic_return.bobbin_logic_return_tail import matches
from research.bobbin.logic_return.bobbin_logic_return_tail_trio import ENTER, LEAVE
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_motion import (
    Motion, Result, rotor,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_schedule import LEFT, RIGHT

INLET = '1212400', '0143132'
OUTLET = '1122240', '0014323'
BEFORE = '22000033113343'
BEHIND = '2211140111122221100002222'


class Meter(Motion):
    def setup_meter(self, delay, data, start):
        if min(delay, data, start) < 0:
            raise ValueError('nonnegative delay and populations required')
        front = self.convert('00', '10', self.text(RIGHT+BEFORE))
        arms = []
        for i in range(3):
            v = self.text(rotor(1)) if i == 0 else 0
            a = self.convert('20' if i == 0 else '00', '04', v)
            arms.append(self.sub(a, self.first+i))
        rear = self.one_step(1, 0, self.pool.join(self.text(BEHIND), *arms, self.text(LEFT)))
        warm = '4'*(36+3*delay)
        wait = '1'*(3*delay)
        west = self.convert(LEAVE[0]+wait, warm, front)
        east = self.convert(warm, ENTER[0][1:]+wait+'0', rear)
        m = self.repeat(self.text('1'), start)
        return self.install_node(self.pool.join(self.units(5*data+3), west, m, self.text('2'), east))


def replay(delay, data, start, periods):
    if periods < 0 or (start+12+delay) % 5 not in (0, 1):
        raise ValueError('nonnegative periods and generated residue 0 or 1 required')
    raw, node = Meter().setup_meter(delay, data, start)
    sweeps = 46+3*delay+12*periods
    bits, elapsed, peak, raw, node = execute(raw, node, sweeps)
    if (start+12+delay) % 5 == 0:
        expected = (('2', data), (rotor(1), 1))
    else:
        expected = (('1'*(4*periods)+'2', data),)
    if not matches(raw, node, elapsed, expected, cursor=4):
        raise AssertionError('unexpected counter, regulator or cursor')
    highs = sum(len(w)*m for w, m in expected)
    return Result(start, data, sweeps, bits, elapsed, highs, peak)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--delay', type=int, default=0)
    parser.add_argument('--data', type=int, default=13)
    parser.add_argument('--start', type=int, default=3)
    parser.add_argument('--periods', type=int, default=3)
    args = parser.parse_args()
    print(replay(args.delay, args.data, args.start, args.periods))
