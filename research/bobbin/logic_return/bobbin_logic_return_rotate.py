"""Replay the register exchange and the partial sweep on the binary source."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_calls import PULSES, execute
from research.bobbin.logic_return.bobbin_logic_return_pressure_short import (
    ACTIVE, GROW, PAIR_FIRST, PAIR_LAST, START, UNIT, Short,
)
from research.bobbin.logic_return.bobbin_logic_return_tail import JUMP, matches
from research.bobbin.logic_return.bobbin_logic_return_tail_factor import BRIDGE, Op
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_end import DROP

KEEP = Op(0, 0, 0, 0)
ONE = Op(0, 0, 0, 1)
MORE = Op(0, 0, 1, 2)
CODES = {
    'pop': ((ONE, KEEP), (KEEP, KEEP)),
    'push': ((ONE, MORE), (MORE, MORE)),
    'swap': ((ONE, KEEP), (MORE, KEEP)),
    'erase': ((None, None), (None, None)),
}
MARKERS = (('44', '14'), ('10', '04'))


def count(x):
    if x < 0:
        raise ValueError('negative counter')
    return (3*5**x-1)//2


def meter(op):
    return DROP if op is None else op.clock()


def paths(kind):
    code = CODES[kind]
    width = max(max(len(START[b])+len(BRIDGE[b])+len(meter(front)),
                    6+len(meter(rear))+len(GROW))
                for b, (front, rear) in enumerate(code))
    for b, (front, rear) in enumerate(code):
        post = BRIDGE[b]+meter(front).rjust(width-len(START[b])-len(BRIDGE[b]), '1')
        a = START[b]+post
        x = ACTIVE[b]+post
        p = PULSES[b]+meter(rear).rjust(width-6-len(GROW), '1')+GROW
        yield a, x, p, a[1:]+'1'


class Machine(Short):
    def install(self, kind, targets):
        first, last = [self.text(PAIR_FIRST)], []
        for b, (_, x, p, e) in enumerate(paths(kind)):
            front, rear = CODES[kind][b]
            m, t = targets[b]
            left = self.pool.pair(self.passive(0 if front is None else front.add), t)
            right = self.pool.pair(self.units(0 if rear is None else rear.add), m)
            first.append(self.sub(self.convert(x[6:]+'1', p[6:]+'3', left), b))
            last.append(self.sub(self.convert(p[6:], e[6:], right), b))
        return self.pool.join(*first), self.pool.join(*last, self.text(PAIR_LAST))

    def load(self, control, x, y):
        first, last = control
        return self.install3(self.pool.join(self.units(count(x)), first,
                                            self.passive(count(y)), last))


def recut(raw, root, t, remaining):
    """Consume the prefix up to the chosen high, retaining every later bit."""
    highs = [0, 0, 1]
    for a, b in raw.nodes[3:]:
        highs.append(highs[a]+highs[b])
    if not 0 <= remaining <= highs[root]:
        raise ValueError('invalid suffix length')

    def split(node, n):
        if not n:
            return 0, node
        if node == 2:
            return 2, 0
        a, b = raw.nodes[node]
        if n <= highs[a]:
            left, right = split(a, n)
            return left, raw.join(right, b)
        left, right = split(b, n-highs[a])
        return raw.join(a, left), right

    prefix, suffix = split(root, highs[root]-remaining)
    out, children = raw.sweep(prefix, t % 5)

    @cache
    def copy(node):
        if node < 3:
            return node
        a, b = raw.nodes[node]
        return out.join(copy(a), copy(b))

    result = out.join(copy(suffix), children)
    copy.cache_clear()
    del copy
    return out, result, t+raw.length[prefix]


class Report(NamedTuple):
    instruction: str
    x: int
    y: int
    next_counters: tuple
    initial_bits: int
    sweeps: int
    partial_commands: int
    total_commands: int
    peak_nodes: int


def replay(kind, x, y):
    machine = Machine()
    markers = MARKERS if kind != 'erase' else (('', ''), ('', ''))
    targets = [tuple(machine.text(w) for w in pair) for pair in markers]
    raw, node = machine.load(machine.install(kind, targets), x, y)
    width = len(next(paths(kind))[0])
    bits, t, peak, raw, node = execute(raw, node, width)
    if (t+raw.length[node]) % 5 != 1:
        raise AssertionError('wrong intermediate write cursor')

    # The observation time only cuts the ordinary binary execution short.
    # The entire suffix and the descendants emitted by the prefix are kept.
    if kind == 'erase':
        counters, parts, remaining = (), (), 0
    else:
        u = y+int(kind == 'push')
        v = max(0, x-int(kind == 'pop'))
        counters = u, v
        first, last = markers[x != 0]
        remaining = len(UNIT)*count(u)+len(first)
        parts = ((UNIT, count(u)), (first, 1), ('2', count(v)), (last, 1))
    raw, node, end = recut(raw, node, t, remaining)
    if not matches(raw, node, end, parts, cursor=3):
        raise AssertionError('wrong final high residues or write cursor')
    if kind == 'erase':
        out, node = raw.sweep(node, end % 5)
        if out.length[node]:
            raise AssertionError('the zero-only tail did not exhaust')
    return Report(kind, x, y, counters, bits, width, end-t, end, max(peak, len(raw.nodes)))


PAIRS = {
    'incX': ('swap', 'push'),
    'incY': ('push', 'swap'),
    'decX': ('pop', 'swap'),
    'decY': ('swap', 'pop'),
}


def pair(kind, x, y):
    """Follow a full CM2 operation, including both exchanges, on a single tape."""
    first, second = PAIRS[kind]
    machine = Machine()

    def flags(b, d):
        return '4'+str(int(b)), '1'+str(int(d))

    def targets(b):
        return [tuple(machine.text(w) for w in flags(b, d)) for d in range(2)]

    choices = [machine.install(second, targets(b)) for b in range(2)]
    control = machine.install(first, choices)
    raw, node = machine.load(control, x, y)
    bits, peak = raw.length[node], len(raw.nodes)
    t = sweeps = partial = 0
    u, v = x, y
    branch = []
    for j, op in enumerate((first, second)):
        width = len(next(paths(op))[0])
        for _ in range(width):
            length = raw.length[node]
            raw, node = raw.sweep(node, t % 5)
            t += length
            peak = max(peak, len(raw.nodes))
        if (t+raw.length[node]) % 5 != 1:
            raise AssertionError('wrong cursor at end of full sweeps')
        sweeps += width
        branch.append(bool(u))
        u, v = v+int(op == 'push'), max(0, u-int(op == 'pop'))
        field = 2 if j else machine.pool.length[choices[branch[0]][0]]
        raw, node, end = recut(raw, node, t, len(UNIT)*count(u)+field)
        if (end+raw.length[node]) % 5 != 3:
            raise AssertionError('wrong cursor after partial sweep')
        partial += end-t
        t = end
    m, z = flags(*branch)
    parts = ((UNIT, count(u)), (m, 1), ('2', count(v)), (z, 1))
    if not matches(raw, node, t, parts, cursor=3):
        raise AssertionError('wrong result or incorrect pair of branch markers')
    return Report(kind, x, y, (u, v), bits, sweeps, partial, t, peak)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--instruction', choices=tuple(CODES)+tuple(PAIRS), default='pop')
    parser.add_argument('--x', type=int, default=4)
    parser.add_argument('--y', type=int, default=6)
    args = parser.parse_args()
    runner = pair if args.instruction in PAIRS else replay
    print(runner(args.instruction, args.x, args.y))


if __name__ == '__main__':
    main()
