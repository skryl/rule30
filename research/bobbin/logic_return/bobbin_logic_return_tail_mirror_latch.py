"""Replay repeated register updates, a two-input instruction and its selected branch."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_program import Compiler
from research.bobbin.logic_return.bobbin_logic_return_race import read
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State

CELL = ('441', '12124')
DIRECT = ('41234441001', '41030441211')
INVERTED = ('41240443322', '41040043303')
GATE = {
    'and': ('102304', '04124444043410111', '20244444003021111'),
    'nand': ('1231234', '03044041244322011', '20104011144333211'),
    'xor': ('301420', '00144013413322211', '21300023412433321'),
    'nor': ('044', '04412413433111111', '24410410434211111'),
}
STOP = State(4, (1,)), State(4, ())


def high(p, d):
    r = (d-p) % 5
    return '3'*r+'0'+'3'*(5-r)


def write(p, q, data):
    return ''.join(high(p, int(d)) for d in data)+'3'*((q-p) % 5)


class Latch(Compiler):
    def aligned(self, bit, state):
        word = write(2+bit, *state)
        return 2, self.text(write(2, 2, word))

    def dispatch(self, branches):
        low = self.aligned(0, branches[0])
        high = self.aligned(1, branches[1])
        node = self.pool.pair(self.text('333'), self.pool.branch(1, 3, high, low))
        return self.convert('023444433', '234444330', node)

    def parts(self, n, op, x, y, branches):
        if n < 0 or op not in GATE or x not in (0, 1) or y not in (0, 1):
            raise ValueError('expected a nonnegative count, gate and two bits')
        seed, start, end = GATE[op]
        before = self.convert('4'*17, start, 0)
        after = self.convert(end, '4'*16+'0', self.dispatch(branches))
        body = self.text(''.join(high(0, int(c)) for c in seed))
        front = self.convert('1'+'4'*10, DIRECT[0], before)
        gaps = (self.convert(DIRECT[1], DIRECT[0], 0),
                self.convert(DIRECT[1], INVERTED[0], body),
                self.convert(INVERTED[1], INVERTED[0], 0),
                self.convert(INVERTED[1], '4'*11, after))
        if n:
            front = self.convert('103'*n, '103'*n, front)
            gaps = tuple(self.convert('134'*n, '103'*n, u) for u in gaps)
        parts = [front]
        for b, gap in zip((x, y, y, x), gaps):
            parts.extend((self.text(CELL[b]), gap))
        if n:
            parts.append(self.convert('103'*n, '031'*n, 0))
        return parts

    def encode(self, n, op, x, y, branches):
        pieces = self.parts(n, op, x, y, branches)
        raw, _, fill = binary_encoder(self.pool)
        node = raw.join(fill(self.pool.join(*pieces)), raw.literal('0'))
        return raw, node


class Report(NamedTuple):
    initial_bits: int
    sweeps: int
    commands: int
    stored: bool
    destination: State


def replay(n, op, x, y, branches=STOP):
    machine = Latch()
    raw, node = machine.encode(n, op, x, y, branches)
    initial = raw.length[node]
    elapsed = 0
    for cycle in range(3*n+44):
        size = raw.length[node]
        raw, node = raw.sweep(node, elapsed % 5)
        elapsed += size
        if cycle+1 == 3*n+28:
            q, data = read(raw, node, elapsed)
            count = len(data)-machine.pool.length[machine.dispatch(branches)]
            if q or count not in (0, 1) or (count and data[0] != 2):
                raise AssertionError('expected a conditional high at residue two')
            stored = bool(count)
    return Report(initial, 3*n+44, elapsed, stored, read(raw, node, elapsed))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('op', choices=GATE)
    parser.add_argument('x', type=int, choices=(0, 1))
    parser.add_argument('y', type=int, choices=(0, 1))
    args = parser.parse_args()
    print(replay(args.n, args.op, args.x, args.y))


if __name__ == '__main__':
    main()
