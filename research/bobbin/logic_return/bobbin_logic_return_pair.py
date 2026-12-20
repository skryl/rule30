"""Write a stack from independent binary streams and read back ternary sums."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_calls import execute
from research.bobbin.logic_return.bobbin_logic_return_tail import JUMP, matches
from research.bobbin.logic_return.bobbin_logic_return_tail_factor import Op
from research.bobbin.logic_return.bobbin_logic_return_tail_trio import (
    ENTER, GROW, SINK, SOURCE, UNIT, Trio,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_end import suffixes
from research.bobbin.logic_return.bobbin_logic_return_weighted import PROGRAMS, last
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import TABLE, scan

TIMES = '02'+JUMP+'4'
CLOCK = '2'*40
REPAIR = tuple(Op(0, 0, 0, add) for add in (4, 3, 3))
MARKERS = ('0', '1', '2')


def sums(x, y):
    if (set(x) | set(y))-set('01') or len(x) != len(y):
        raise ValueError('two binary words of equal length required')
    return tuple(int(a)+int(b) for a, b in zip(x, y))


def stack(data, initial):
    count = initial
    for value in reversed(data):
        count = 5*count+3+3*value
    return count+5


def fold(data):
    state = 0
    for value in data:
        state = (2*state+value) % 3
    return state


class Machine(Trio):
    def west(self, x):
        node = 0
        for bit in x:
            add = self.text('0'*(3*int(bit)))
            node = self.convert(CLOCK, TIMES, self.pool.pair(node, add))
        return node

    def east(self, y, program):
        adapter = self.convert('2'+GROW, GROW+'0', program)
        node = self.pool.pair(self.text('00000'), adapter)
        for bit in y:
            add = self.text('0'*(3+3*int(bit)))
            node = self.convert(TIMES, CLOCK, self.pool.pair(add, node))
        return node

    def finish(self, target):
        word = self.text(last(target))
        arms = []
        paths = suffixes([None]*3)
        for i, path in enumerate(paths):
            term = self.convert(SOURCE[i]+path, SINK[i]+path+'0', word)
            arms.append(self.sub(term, self.first+i))
        if len(ENTER[0])+len(paths[0]) != 98:
            raise AssertionError('unexpected terminal duration')
        return self.pool.join(self.left, *arms, self.right)

    def decoder(self, depth, launch):
        if launch and depth is None:
            raise ValueError('terminal dispatch needs all pop instructions')

        @cache
        def build(k, state):
            if not k:
                return self.finish(PROGRAMS[state]) if launch else self.text(MARKERS[state])
            next_codes = tuple(build(k-1, (2*state+i) % 3) for i in range(3))
            node, duration = self.program(REPAIR, next_codes)
            if duration != 77:
                raise AssertionError('unexpected pop duration')
            return node

        return 0 if depth is None else build(depth, 0)

    def install_pair(self, x, y, initial, depth, launch):
        west = self.west(x)
        count = self.repeat(self.text('0'), initial)
        east = self.east(y, self.decoder(depth, launch))
        raw, node = self.install_node(self.pool.join(west, count, east))
        return raw, raw.join(node, raw.literal('00'))


class Report(NamedTuple):
    initial_bits: int
    commands: int
    sweeps: int
    peak_nodes: int
    stack_count: int
    readout: tuple
    remaining: int
    program: str | None


def replay(x, y, initial=4, depth=None, launch=False):
    """depth=None writes the stack. A depth from 0 to len(x) also reads that many pairs."""
    data = sums(x, y)
    if initial < 0 or (depth is not None and not 0 <= depth <= len(data)):
        raise ValueError('invalid register count or read depth')
    if launch and (initial % 5 != 4 or depth != len(data)):
        raise ValueError('terminal dispatch requires low digit 4 and a complete read')
    raw, node = Machine().install_pair(x, y, initial, depth, launch)
    pops = depth or 0
    sweeps = 40*len(x)+19+77*pops+(100 if launch else 0)
    bits, t, peak, raw, node = execute(raw, node, sweeps)
    seen = data[:pops]
    count = stack(data[pops:], initial)
    state = fold(seen)
    program = None
    if launch:
        program = PROGRAMS[state]
        q, digits = scan(0, program)
        expected = ''.join(TABLE[d] for d in digits)
        if t % 5 != q or raw.length[node] != len(expected) or raw.bits(node) != expected:
            raise AssertionError('the selected binary program did not launch')
    else:
        parts = [(UNIT, count)]
        if depth is not None:
            parts.append((MARKERS[state], 1))
        if not matches(raw, node, t, parts, cursor=0):
            raise AssertionError('wrong reader state or remaining stack')
    return Report(bits, t, sweeps, peak, stack(data, initial), seen, count, program)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('left')
    parser.add_argument('right')
    parser.add_argument('--initial', type=int, default=4)
    parser.add_argument('--read', type=int, help='number of ternary sums to pop')
    parser.add_argument('--launch', action='store_true',
                        help='full read plus binary dispatch, costly even for two bits')
    args = parser.parse_args()
    depth = len(args.left) if args.launch else args.read
    print(replay(args.left, args.right, args.initial, depth, args.launch))


if __name__ == '__main__':
    main()
