"""One running register writes the instruction for a second live register.

Long literal words are stored as concatenation DAGs. The simulator
executes the five binary rules on those words without using the predicted
choice or the eventual output to advance any step.
"""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from .bobbin_logic_return_cycler import Cycler
from .bobbin_logic_return_cycler_relay import (
    FINAL, IDLE, LEFT, OUT, RIGHT, ZERO_TEST, data, digits, stage,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan

SIGNALS = ('4300', '1430')
CLEAR = ('041440020233432242424303443410', '420120001334011110311443110000')
REST = ('3140014320233114013410130322014', '4320402243203421311214341030000')
PACKETS = (
    '2221111331110001114010000331140043122',
    '2221111331110001140330000143331110003340043122',
    '2221112222331110000331400400031113311140100003340043122',
    '2221103300111000331140043122',
    '222111222233111000033111400423122',
    '2221112222331110110000331110004334311100003300043122',
    '2221112222331101211110000100003311140043122',
    '2221331110001133133311000010000331140043122',
    '22211122223311100003311140040010003122',
    '222111133113310003322220000311100003311140043122',
)
BEFORE = '22211113311100013333'
AFTER = '311110033003122'
STILL = '0'*31


class Run(NamedTuple):
    bits: int
    selected_at: int
    commands: int
    answer: str


class Dispatch(Cycler):
    """Build both alternatives. Neither register occurs inside a packet."""

    def __init__(self):
        super().__init__()
        self.emit = cache(self._emit)

    def _emit(self, b, node):
        item = self.pool.nodes[node]
        if isinstance(item, tuple):
            return self.pool.pair(self.emit(b, item[0]), self.emit(b, item[1]))
        return self.pool.join(*(self.text(PACKETS[b*5+int(x)]) for x in item))

    def sides(self, j, flags):
        # The two destinations have the same time driver after their right guards.
        end = self.convert(OUT*j+FINAL, '020300'*j+'020334', self.text(stage(flags)))
        front = self.pool.pair(*(self.emit(b, self.convert(
            REST[b], STILL, self.text(LEFT) if b else 0)) for b in (0, 1)))
        last = self.pool.pair(*(self.emit(b, self.convert(
            STILL, CLEAR[b]+'0', self.pool.pair(self.text(RIGHT if b else IDLE), end)))
            for b in (0, 1)))
        return front, last

    def build(self, k, n, j, m, flags=ZERO_TEST):
        if min(k, n, j, m) < 0:
            raise ValueError('expected nonnegative pass and register counts')
        front, last = self.sides(j, flags)
        silent = '0'*(6*k+6)
        layout = self.pool.join(
            self.text(LEFT), self.pool.copies(self.text('0'), n), self.text(RIGHT),
            self.convert(OUT*k+FINAL, silent, self.pool.pair(front, self.text(BEFORE))),
            self.pool.copies(self.text('0'), m),
            self.convert(silent, silent, self.text(AFTER)),
            self.convert(silent, '020300'*k+'020334', last),
        )
        return self.literal(0, layout)


def replay(k, n, j, m, flags=ZERO_TEST):
    if (n+k) % 5 not in (0, 2):
        raise ValueError('branch contract requires the first result to be 0 or 2 mod 5')
    raw, node = Dispatch().build(k, n, j, m, flags)
    size = raw.length[node]
    cmd = 0
    for i in range(1, 6*(k+j)+52):
        width = raw.length[node]
        raw, node = raw.sweep(node, cmd % 5)
        cmd += width
        if i == 6*k+41:
            selected = cmd
            branch = (n+k) % 5 == 2
            initial = scan(cmd, raw.bits(node))
            want = digits(data(branch, m))
            if initial.write or initial.ones[:len(want)] != want:
                raise AssertionError('the second instruction was not regenerated')
    answer = raw.bits(node)[-3]
    if answer != flags[5*branch+(m+j*branch) % 5]:
        raise AssertionError('the carried operand produced the wrong flag')
    return Run(size, selected, cmd, answer)


def main():
    p = ArgumentParser(description=__doc__)
    for name in ('k', 'n', 'j', 'm'):
        p.add_argument(name, type=int)
    p.add_argument('--flags', default=ZERO_TEST)
    print(replay(**vars(p.parse_args())))


if __name__ == '__main__':
    main()
