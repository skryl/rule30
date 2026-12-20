"""Direct finite-budget CM2 programs with one run of zeros per counter."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder, packets
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import (
    bead, control, guard, single,
)
from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import Pool
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan
from research.forward_loom_bobbin.scale.forward_loom_bobbin_scale import ROUTES

# CM2 fall-through instructions. A positive test decrements and jumps.
# A zero test leaves the counter alone and advances one instruction.
EXAMPLE = (('x-', 2), ('y+',), ('y-', 4), ('x+',))

PATH = ('43444444432410203441131330321304410441344444444410',
        '43444444432410344441121103141110423444433314444110')
REPLY = (PATH[0], '43444444432411444441432300120121423444433114444120')
CALLER = tuple('0'+s[:-1] for s in REPLY)
WEST = '11000011121111011101110043122221331033110220002220'
EAST = '000124400312331034102221101220300011100033'
BACK = '00011110000341320001220033431222211410111'
PARK, RESUME = BACK+WEST[:32], WEST[32:]
STILL = '0'*50
GROW = '4'+ROUTES['push'][0][:-1]+'0'*14
CLEAR = '4'+ROUTES['clear'][0]+'0'*12


def spare(start):
    return ('0'*start+'1014101'+'4'+'0'*(42-start),
            '0'*start+'2412301'+'44444444444330'+'0'*(29-start))


def units(n):
    if n < 0:
        raise ValueError('counters must be nonnegative')
    return (5**n-1)//4


class Compiler:
    """All nodes name literal high residues or pairs of such nodes."""

    def __init__(self):
        self.pool = Pool()
        self.packet = packets(self.pool)
        self.drift = cache(self._drift)
        self.convert = cache(self._convert)
        self.text = cache(self._text)

    def _text(self, digits):
        s = ''.join(map(str, digits))
        return self.pool.join(*(self.pool.leaf(s[k:k+16]) for k in range(0, len(s), 16)))

    def _drift(self, n, node, p):
        """Drift.deposit with the final cursor correction deferred."""
        pool = self.pool
        data = pool.nodes[node]
        if isinstance(data, tuple):
            q, u = self.drift(n, data[0], p)
            r, v = self.drift(n, data[1], q)
            return r, pool.pair(u, v)
        age = 2*(n//2-1)
        marker, drift = bead(age)
        digits = tuple(map(int, data))
        if n % 2:
            digits = single(digits)
        parts = []
        for x in digits:
            q = (x-2) % 5
            parts.append(pool.leaf('1'*((q-p-drift) % 5)+str(marker)))
            p = q
        return p, pool.join(*parts)

    def _convert(self, s, t, node):
        if len(s) != len(t) or len(s) < 2:
            raise ValueError('equal phase paths of length at least two required')
        j = len(s)//2-1
        q, out = self.drift(len(s), node, 4)
        return self.pool.join(self.text(control(tuple(map(int, s)))), self.text(guard(j, 2)),
                              out, self.pool.leaf('1'*((4-q) % 5)), self.text(guard(j, 3)),
                              self.text(control(tuple(map(int, t)), True)))

    def edge(self, k, s, t, l, r, a, c):
        """Change phases on each side of a two-way program packet."""
        u = self.convert(s[0][k+7:], t[0][k+7:], a)
        v = self.convert(s[1][k+7:], t[1][k+7:], c)
        root = self.pool.join(self.text(l), self.packet(u, v), self.text(r))
        return self.convert(s[0][:k], t[0][:k], root)

    def read(self, side, a, c):
        if side == 'x':
            spec = ((14, CALLER, PATH, WEST, EAST),
                    (13, REPLY, spare(13), WEST, PARK),
                    (13, spare(13), REPLY, RESUME, BACK))
        elif side == 'y':
            spec = ((14, CALLER, spare(14), WEST, PARK),
                    (14, spare(14), PATH, RESUME, EAST),
                    (13, REPLY, REPLY, WEST, BACK))
        else:
            raise ValueError('choose x or y')
        return tuple(self.edge(*args, u, v) for args, u, v in zip(spec, a, c))

    def plain(self, a, s, t):
        return (self.convert(STILL, s, a[0]), self.convert(s, t, a[1]),
                self.convert(t, STILL, a[2]))

    def put(self, side, a):
        f, m, r = a
        if side == 'x':
            return self.plain((f, self.pool.pair(self.pool.leaf('0'), m), r), GROW, STILL)
        if side == 'y':
            return self.plain((f, m, self.pool.pair(self.pool.leaf('0'), r)), STILL, GROW)
        raise ValueError('choose x or y')

    def program(self, table, budget, pc=0):
        """Compile both branches. Neither initial counter enters this function."""
        if min(budget, pc) < 0:
            raise ValueError('negative budget or address')

        @cache
        def stage(q, k):
            if k == 0:
                end = self.pool.leaf('0') if q < len(table) else 0
                return self.plain((0, 0, end), CLEAR, CLEAR)
            if q >= len(table):
                return self.plain(stage(q, k-1), STILL, STILL)
            op = table[q]
            if op in (('x+',), ('y+',)):
                return self.put(op[0][0], stage(q+1, k-1))
            if len(op) == 2 and op[0] in ('x-', 'y-') and op[1] >= 0:
                return self.read(op[0][0], stage(q+1, k-1), stage(op[1], k-1))
            raise ValueError(f'invalid CM2 instruction {op}')

        return stage(pc, budget)

    def install(self, banks, x, y):
        if min(x, y) < 0:
            raise ValueError('nonnegative unary lengths required')
        p = self.pool
        node = p.join(banks[0], p.copies(p.leaf('0'), x),
                      banks[1], p.copies(p.leaf('0'), y), banks[2])
        raw, _, bits = binary_encoder(p)
        return raw, bits(node)


class Result(NamedTuple):
    length: int
    commands: int
    sweeps: int
    cursor: int
    highs: tuple[int, ...]
    largest_graph: int


def replay(raw, node, sweeps):
    """Pop every old bit once with the five binary appendants each sweep."""
    size, t, largest = raw.length[node], 0, len(raw.nodes)
    for _ in range(sweeps):
        width = raw.length[node]
        raw, node = raw.sweep(node, t % 5)
        t += width
        largest = max(largest, len(raw.nodes))
    if raw.length[node] > 1_000_000:
        raise AssertionError('unexpected large final state')
    state = scan(t, raw.bits(node))
    return Result(size, t, sweeps, state.write, state.ones, largest)


def run(table, budget, x, y, pc=0):
    compiler = Compiler()
    banks = compiler.program(table, budget, pc)
    return replay(*compiler.install(banks, units(x), units(y)), 50*(budget+1))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--budget', type=int, default=2)
    parser.add_argument('--x', type=int, default=1)
    parser.add_argument('--y', type=int, default=1)
    args = parser.parse_args()
    print(run(EXAMPLE, args.budget, args.x, args.y))


if __name__ == '__main__':
    main()
