"""Conditional continuation and two aligned population lengths in the five-rule source."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_program import Compiler
from research.bobbin.logic_return.bobbin_logic_return_race import read
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_carry import MARK
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_latch import write
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import convert
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State

GATES = {
    'clear': ('010', '01'),
    'set': ('400', '40'),
    'zero': ('04144', '0410'),
    'start': ('0421344430144444444331', '042144443024444444433'),
}
FRONT = '33000033332223'
TAIL = '0333323033313223033332223000033332303333222230033332222'
PACKET = (
    '0003333222230000333323033332300',
    '0333323033332223000033311133003333230003333230000',
    '33332300333323000333322223',
    '0003333222300003333230333322300',
    '00333323000',
)
SELECT_FRONT = '222322332000222000022242200002'
SELECT_REAR = '2220202200030000111000110000'
SELECT_PACKET = (
    '22200202200002222120222000022220022',
    '22200020220000222212022200002222022',
    '222000020220000222212022200002',
    '22220220000222212022200002222000022',
    '22202022000022221202220000222200022',
    '2212222000022200022202202222000022',
    '222022221222200002220002220220222200022',
    '222002222122220000222000222022022220022',
    '222000222212222000022200022202202222022',
    '2220000222212222000022200022202202',
)
KICK = ('222020220000222000022212200002', '22220220000222000022212200002')


def digits(word):
    u = tuple(map(int, word))
    if any(i not in range(5) for i in u):
        raise ValueError('five-phase digits required')
    return u


def one_way(word):
    """The false branch drains and the true branch gets two extra units."""
    return write(1, 1, FRONT+''.join(PACKET[i] for i in digits(word))+TAIL)


def two_way(arms):
    """The payload the 5-sweep reader hands to the 4-sweep decoder."""
    if len(arms) != 2 or any(p not in range(5) for p, _ in arms):
        raise ValueError('expected two successor states')
    pieces = ''.join(SELECT_PACKET[5*b+i] for b, (_, t) in enumerate(arms) for i in digits(t))
    tune = KICK[0]*((arms[0].write-4) % 5)+KICK[1]*((4-arms[1].write) % 5)
    return write(4, 4, SELECT_FRONT+pieces+tune+SELECT_REAR)


def script(arms):
    return convert(digits('0410'), digits('4144'), digits(two_way(arms)))


class Report(NamedTuple):
    bits: int
    sweeps: int
    commands: int
    state: State


class Select(Compiler):
    def bank(self, n, b):
        if n < 0 or b not in (0, 1):
            raise ValueError('a nonnegative count and one stored bit are required')
        return self.pool.pair(self.pool.copies(self.text('1'), n), self.text(MARK[b]))

    def install(self, n, b, m, arms):
        if m < 0:
            raise ValueError('negative east population')
        controller = self.text(script(arms))
        body = self.pool.join(self.bank(n, b), controller, self.pool.copies(self.text('2'), m))
        raw, _, fill = binary_encoder(self.pool)
        return raw, fill(body)

    def gate(self, n, b, kind, tail):
        path, stem = GATES[kind]
        before = self.convert('4'+stem, path, 0)
        after = self.convert(stem, stem, self.text(digits(tail)))
        body = self.pool.join(before, self.bank(n, b), after)
        raw, _, fill = binary_encoder(self.pool)
        return raw, raw.join(fill(body), raw.literal('0000'))


def run(raw, root, sweeps):
    bits = raw.length[root]
    elapsed = 0
    for _ in range(sweeps):
        n = raw.length[root]
        raw, root = raw.sweep(root, elapsed % 5)
        elapsed += n
    return Report(bits, sweeps, elapsed, read(raw, root, elapsed))


def replay(n, b, m, arms):
    return run(*Select().install(n, b, m, arms), 9)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('west', type=int)
    parser.add_argument('bit', type=int, choices=(0, 1))
    parser.add_argument('east', type=int)
    parser.add_argument('--off', default='122', help='continuation when the stored bit is clear')
    parser.add_argument('--on', default='11022', help='continuation when the stored bit is set')
    args = parser.parse_args()
    arms = (State(0, digits(args.off)), State(0, digits(args.on)))
    print(replay(args.west, args.bit, args.east, arms))


if __name__ == '__main__':
    main()
