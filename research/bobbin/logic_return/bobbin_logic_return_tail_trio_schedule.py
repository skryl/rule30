"""Binary replay of a finite schedule of two-way affine calls with a carried field."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_calls import execute
from research.bobbin.logic_return.bobbin_logic_return_tail import matches
from research.bobbin.logic_return.bobbin_logic_return_tail_factor import Op
from research.bobbin.logic_return.bobbin_logic_return_tail_trio import (
    DIGITS, ENTER, SINK, SOURCE, UNIT, Trio, suffixes,
)

LEFT = '20140111121331003111011140220331000022001111'
RIGHT = '100111004010110012220021100002222'
HISTORIES = ('0010400', '1040000')
QUIET = '0'*93
RELEASE = '0'*91+'20'
DOUBLE = Op(1, 0, 0, 1)
TABLE = (DOUBLE, Op(0, 1, 0, 3), DOUBLE)


class Store(Trio):
    def __init__(self):
        super().__init__()
        self.encode = cache(self._encode)
        self.timer = cache(self._timer)
        self.flanks = cache(self._flanks)
        self.lift = cache(self._lift)

    def _lift(self, phases, target):
        node = self.convert(phases, target, 0)
        arms = [self.sub(node, self.first+i) for i in range(3)]
        return self.pool.join(self.text(RIGHT), *arms, self.text(LEFT))

    def _encode(self, node, p):
        data = self.pool.nodes[node]
        if isinstance(data, tuple):
            q, a = self.encode(data[0], p)
            r, b = self.encode(data[1], q)
            return r, self.pool.pair(a, b)
        out = ''
        for d in data:
            q = (int(d)-1) % 5
            out += '2'*((q-p) % 5)+'0'
            p = q
        return p, self.text(out)

    def pack(self, node):
        p, out = self.encode(node, 0)
        return self.pool.pair(out, self.text('2'*(-p % 5)))

    def _timer(self, n, node):
        if n == 0:
            return node
        k = (n-1)//2
        return self.later(k+1, self.timer(n-1-k, node))

    def later(self, n, node):
        if n == 0:
            return node
        return self.pool.join(self.timer(n-1, self.lift(QUIET, RELEASE)),
                              self.pack(node), self.timer(n-1, self.lift(RELEASE, QUIET)))

    def _flanks(self, table):
        left, right = [self.left], []
        for i, path in enumerate(suffixes(table)):
            if len(ENTER[i])+len(path) != 100:
                raise ValueError('expected a 100-sweep table')
            a = self.convert(SOURCE[i]+path, QUIET, self.units(table[i].add))
            b = self.convert(QUIET, SINK[i]+path+'0', 0)
            left.append(self.sub(a, self.first+i))
            right.append(self.sub(b, self.first+i))
        return (self.pool.join(*left, self.text(LEFT)),
                self.pool.join(self.text(RIGHT), *right, self.right))

    def program(self, tables):
        if not tables:
            return 0, 0
        if len(tables) == 1:
            return self.flanks(tables[0])
        k = len(tables)//2
        a, b = self.program(tables[:k])
        c, d = self.program(tables[k:])
        return self.pool.pair(a, self.later(k, c)), self.pool.pair(self.later(k, d), b)

    def setup(self, tables, n, payload):
        if n < 0 or set(payload)-set('01'):
            raise ValueError('nonnegative operand and binary payload required')
        a, b = self.program(tables)
        return self.install_node(self.pool.join(self.units(n), a,
                                                self.text(payload.replace('1', '2')), b))


class Result(NamedTuple):
    operands: tuple
    payload: str
    sweeps: int
    bits: int
    commands: int
    peak_nodes: int


def replay(n, tables, payload):
    """Construct the input before computing any comparison values."""
    raw, node = Store().setup(tables, n, payload)
    sweeps = 100*len(tables)
    bits, elapsed, peak, raw, node = execute(raw, node, sweeps)
    values = [n]
    for table in tables:
        x, r = divmod(values[-1], 5)
        if r not in (1, 3):
            raise ValueError('a call encountered an unsupported residue')
        values.append(table[DIGITS.index(r)].evaluate(x))
    expected = ((UNIT, values[-1]), (payload.replace('1', '2'), 1))
    if not matches(raw, node, elapsed, expected, cursor=0):
        raise AssertionError('unexpected output or cursor')
    return Result(tuple(values), payload, sweeps, bits, elapsed, peak)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--operand', type=int, default=8)
    parser.add_argument('--calls', type=int, default=2)
    parser.add_argument('--payload', default='01001')
    args = parser.parse_args()
    if args.calls < 0:
        parser.error('a nonnegative number of calls is required')
    print(replay(args.operand, (TABLE,)*args.calls, args.payload))
