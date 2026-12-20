"""Run two affine instructions on one repeated population in the five-rule source."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_ages import Ages
from research.bobbin.logic_return.bobbin_logic_return_calls import execute
from research.bobbin.logic_return.bobbin_logic_return_pressure_short import (
    ACTIVE, GROW, PAIR_FIRST, PAIR_LAST, START, UNIT,
)
from research.bobbin.logic_return.bobbin_logic_return_tail import JUMP, matches

TWICE = '32244441444444444444412'
THRICE = '324344411444444324102423444444431040330'
BRIDGE = ('04441344444444332', '4444444444441044334')
FINAL = '404'


class Op(NamedTuple):
    twos: int
    threes: int
    fives: int
    add: int

    def clock(self):
        if min(self) < 0:
            raise ValueError('negative exponent or additive term')
        return TWICE*self.twos+THRICE*self.threes+JUMP*self.fives

    def evaluate(self, n):
        return 2**self.twos * 3**self.threes * 5**self.fives * n + self.add


EXAMPLE = (Op(1, 1, 0, 1), Op(0, 1, 0, 2))


def phases(code):
    if len(code) != 2:
        raise ValueError('provide one instruction per low digit')
    paths = [BRIDGE[b]+op.clock() for b, op in enumerate(code)]
    width = max(len(START[b])+len(q) for b, q in enumerate(paths))
    for b, q in enumerate(paths):
        suffix = q.ljust(width-len(START[b]), '1')+GROW
        yield START[b]+suffix, ACTIVE[b]+suffix, START[b][1:]+suffix+'3'


def next_state(code, count):
    n, r = divmod(count, 5)
    if n < 0 or r not in (1, 2):
        raise ValueError('population must have low digit 1 or 2 at entry')
    return code[r-1].evaluate(n)


class Factor(Ages):
    def units(self, n):
        return self.repeat(self.text(UNIT), n)

    def program(self, code, depth):
        """Compile both data branches at each level without inspecting the input."""
        if depth < 1:
            raise ValueError('positive depth required')
        routes = list(phases(code))
        node = self.text(FINAL)
        for _ in range(depth):
            arms = []
            for b, (_, x, end) in enumerate(routes):
                payload = self.pool.pair(self.units(code[b].add), node)
                arms.append(self.sub(self.convert(x[6:], end[6:], payload), b))
            node = self.pool.join(self.text(PAIR_FIRST), *arms, self.text(PAIR_LAST))
        return node, len(routes[0][0])*depth


class Report(NamedTuple):
    sequence: tuple
    sweeps: int
    bits: int
    commands: int
    peak_nodes: int


def replay(count=26, depth=3, code=EXAMPLE):
    machine = Factor()
    program, sweeps = machine.program(code, depth)
    raw, node = machine.install3(machine.pool.pair(machine.units(count), program))
    trace = [count]
    for _ in range(depth):
        trace.append(next_state(code, trace[-1]))
    bits, t, peak, raw, node = execute(raw, node, sweeps)
    if not matches(raw, node, t, ((UNIT, trace[-1]), (FINAL, 1))):
        raise AssertionError('unexpected final high residues or cursor')
    return Report(tuple(trace), sweeps, bits, t, peak)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--count', type=int, default=26)
    parser.add_argument('--depth', type=int, default=3)
    args = parser.parse_args()
    print(replay(args.count, args.depth))


if __name__ == '__main__':
    main()
