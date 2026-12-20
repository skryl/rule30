"""Finite-control arithmetic with terminal erasure on the five-appendant source."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_calls import execute
from research.bobbin.logic_return.bobbin_logic_return_tail import JUMP, matches
from research.bobbin.logic_return.bobbin_logic_return_tail_factor import Op
from research.bobbin.logic_return.bobbin_logic_return_tail_trio import (
    DIGITS, ENTER, GROW, SINK, SOURCE, Trio,
)

DROP = JUMP+'20'


def suffixes(code):
    if len(code) != 3:
        raise ValueError('supply three instructions')
    paths = [DROP if op is None else op.clock()+GROW for op in code]
    length = max(len(a)+len(s) for a, s in zip(ENTER, paths))
    return [s.rjust(length-len(a), '1') for a, s in zip(ENTER, paths)]


class Machine(Trio):
    def compile(self, instructions, depth, state):
        """Each entry is an operation and successor, or None and a stop decision."""
        if depth < 0:
            raise ValueError('negative depth')

        @cache
        def program(k, s):
            if not k:
                return self.text('0')
            row = instructions[s]
            paths = suffixes([op for op, _ in row])
            arms = []
            for i, (op, target) in enumerate(row):
                if op is None:
                    payload = 0 if target else self.text('0')
                else:
                    payload = self.pool.pair(self.units(op.add), program(k-1, target))
                node = self.convert(SOURCE[i]+paths[i], SINK[i]+paths[i]+'0', payload)
                arms.append(self.sub(node, self.first+i))
            return self.pool.join(self.left, *arms, self.right)

        return program(depth, state)


# Low digit order is 3, 1, 4. The first live arm replaces 5x+3 by x+3.
SAMPLE = (((Op(0, 0, 0, 3), 0), (None, True), (None, False)),)


class Report(NamedTuple):
    count: int
    stop: bool
    calls: int
    sweeps: int
    bits: int
    commands: int
    peak_nodes: int


def replay(count, depth=1, instructions=SAMPLE, state=0):
    machine = Machine()
    program = machine.compile(instructions, depth, state)
    raw, node = machine.install_node(machine.pool.pair(machine.units(count), program))
    sweeps = 0
    n = count
    for k in range(depth):
        n, digit = divmod(n, 5)
        if digit not in DIGITS:
            raise ValueError('input leaves the three supported residues')
        row = instructions[state]
        paths = suffixes([op for op, _ in row])
        sweeps += len(ENTER[0])+len(paths[0])
        op, target = row[DIGITS.index(digit)]
        if op is None:
            break
        n, state = op.evaluate(n), target
    else:
        raise ValueError('insufficient depth to reach a terminal instruction')
    bits, t, peak, raw, node = execute(raw, node, sweeps)
    expected = () if target else (('0', 1),)
    if not matches(raw, node, t, expected, cursor=0):
        raise AssertionError('unexpected terminal state')
    # A high-free binary word may contain trailing zeroes. The next
    # complete sweep consumes them and must keep a live high otherwise.
    raw, node = raw.sweep(node, t % 5)
    if (raw.length[node] == 0) != target:
        raise AssertionError('unexpected binary exhaustion')
    return Report(count, target, k+1, sweeps, bits, t, peak)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--count', type=int, default=26)
    parser.add_argument('--depth', type=int, default=1)
    args = parser.parse_args()
    print(replay(args.count, args.depth))


if __name__ == '__main__':
    main()
