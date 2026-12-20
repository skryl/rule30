"""A unary register with commands installed in pairs of live Bobbin markers."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_program import Compiler
from research.bobbin.logic_return.bobbin_logic_return_race import read
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_latch import CELL, write
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_pending import positions
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_race import lift
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State

WEST = '03012102421401434433332222'
EAST = '233122012221023120'
LEFT = ('412404433201', '410400433011')
RIGHT = ('400123444102', '400103044123')
WAIT = ('103'*5+'40203', '134'*5+'40234')
PATH = ('00000104', '43014444')
POLICIES = (
    '12',  # 0
    '20',  # 1
    '0',  # 2
    '002',  # 3
    '331',  # 4
    '34',  # 5
    '031',  # 6
    '10223',  # 7
    '4',  # 8
    '43',  # 9
    '24',  # 10
    '3313',  # 11
    '313',  # 12
    '103',  # 13
    '11023',  # 14
    '02231',  # 15
    '3',  # 16
    '13',  # 17
    '',  # 18
    '21',  # 19
    '342',  # 20
    '4342',  # 21
    '3333',  # 22
    '13333',  # 23
    '433',  # 24
    '24033',  # 25
    '402',  # 26
    '21401',  # 27
    '33',  # 28
    '024033',  # 29
    '03',  # 30
    '11103',  # 31
)


def meter(word):
    return lift(lift(lift(write(1, 1, word))+'33'))


class Counter(Compiler):
    def pieces(self, value, program):
        if value < 0 or set(program)-set('01'):
            raise ValueError('nonnegative start and binary commands required')
        left, right = [], []
        enter = self.convert('4'*8, '30044112', 0)
        exit_ = self.convert('32412044', '4'*8, 0)
        for i, bit in enumerate(program):
            p, wait, sent = '4'*(20*i), WAIT[0]*i, WAIT[1]*i
            a, b = p+'4'*12, p+'0'*12
            nw = self.convert(a, wait+LEFT[0], enter)
            sw = self.convert(sent+LEFT[1], b, self.text(WEST))
            ne = self.convert(b, wait+RIGHT[0], self.text(EAST))
            se = self.convert(sent+RIGHT[1], a, exit_)
            data = self.text(CELL[int(bit)])
            left.extend([sw, data, nw])
            right.extend([ne, data, se])
        middle = self.pool.pair(self.pool.copies(self.text('1'), value), self.text('0'))
        return list(reversed(left))+[middle]+right

    def install(self, value, program, policy=None):
        parts = self.pieces(value, program)
        if policy is not None:
            if policy not in range(32):
                raise ValueError('policy must be a five-bit mask')
            receipt = self.text(meter(POLICIES[policy]))
            arm = '4'*(20*len(program))
            parts.append(self.convert(arm, arm, receipt) if arm else receipt)
        raw, _, fill = binary_encoder(self.pool)
        return raw, raw.join(fill(self.pool.join(*parts)), raw.literal('0000'))


class Report(NamedTuple):
    initial_bits: int
    sweeps: int
    commands: int
    register: int
    outcome: str


def replay(value, program, policy=None):
    raw, node = Counter().install(value, program, policy)
    initial = raw.length[node]
    elapsed = 0
    for _ in range(20*len(program)):
        size = raw.length[node]
        raw, node = raw.sweep(node, elapsed % 5)
        elapsed += size
    q, data = read(raw, node, elapsed)
    count = data.index(0)
    suffix = '' if policy is None else meter(POLICIES[policy])
    if (q, data) != State(4, tuple(map(int, '1'*count+'0'+suffix))):
        raise AssertionError('register or terminal suffix corrupt')
    base = 20*len(program)
    if policy is None:
        return Report(initial, base, elapsed, count, 'stored')
    for extra in range(44):
        q = (elapsed+raw.length[node]) % 5
        _, alphabet = positions(raw, node, elapsed % 5, 0)
        if not raw.length[node]:
            return Report(initial, base+extra, elapsed, count, 'exhausted')
        if alphabet and ((q == 4 and 3 not in alphabet) or
                         (q == 0 and max(alphabet) <= 2) or
                         (q == 1 and alphabet == {2})):
            return Report(initial, base+extra, elapsed, count, 'live')
        size = raw.length[node]
        raw, node = raw.sweep(node, elapsed % 5)
        elapsed += size
    raise AssertionError('verified mask failed to settle')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('value', type=int)
    parser.add_argument('program')
    parser.add_argument('--mask', type=int)
    args = parser.parse_args()
    print(replay(args.value, args.program, args.mask))


if __name__ == '__main__':
    main()
