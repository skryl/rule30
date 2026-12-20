"""A polynomial-size circuit compiler for the raw five-rule Bobbin queue.

Each instruction is a Boolean literal or a pair (i,j) for NAND of two
earlier results. The final instruction decides the terminating branch.
"""
from argparse import ArgumentParser
from ast import literal_eval
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return import replay
from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import Pool

WAIT = ('1040001040', '1401401040')
FIRE = ('1040001140', '1401401140')
DONE = '0400010401'
LEFT = '10020001111'
RIGHT = LEFT*4
TOKEN = ('2', '002000', '020000', '0002000200222200', '0002200020022200')
SELECTOR = (
    (
        '103344211100010031221110020431100040400311',
        '42022200333434024422031402001111',
        '4334310222212241101043242110001110040311',
        '103311020104200143103424444211000400400311',
        '101343343100044440002400244442110004400311',
    ),
    (
        '104111134314424331110003324124300314342440311',
        '1033113441011222410114103000042121000100040311',
        '422014100400134311121033244404211000400400311',
        '4220331343110414422030003422434331000400400311',
        '4202233111124311214242241110200431100040400311',
    ),
)
TAIL = ('2', '313333', '1', '33101111333', '33110111333')
STORE = ('', '100020002222111')
ERASE = ('', '4222210001111')
REST = '414101444004410331211400033'
RESET = tuple(a+REST for a in ERASE)
RESULT = ('33', '333')
STOP = ('2', '')


class Circuit:
    """Optional sharing speeds simulation. Lengths always count expanded bits."""

    def __init__(self):
        self.pool = Pool()
        self.text = cache(self._text)
        self.sub = cache(self._sub)
        self.delay = cache(self._delay)
        tables = (TOKEN,) + tuple(tuple(''.join(row[int(x)] for x in tail) for tail in TAIL)
                                  for row in SELECTOR)
        self.tables = tuple(tuple(map(self.text, table)) for table in tables)

    def _text(self, w):
        return self.pool.join(*(self.pool.leaf(w[i:i+16]) for i in range(0, len(w), 16)))

    def _sub(self, node, mode):
        data = self.pool.nodes[node]
        if isinstance(data, tuple):
            return self.pool.pair(self.sub(data[0], mode), self.sub(data[1], mode))
        return self.pool.join(*(self.tables[mode][int(x)] for x in data))

    def _delay(self, n, t):
        if n == 0:
            return t
        left, right = (n-1)//2, n//2
        return self.pool.join(self.delay(left, self.text(LEFT)), self.sub(self.delay(right, t), 0),
                              self.delay(left, self.text(RIGHT)))

    def pick(self, n, i, f):
        if i >= n:
            return self.delay(n, f[0])
        return self.delay(i, self.pool.pair(self.sub(f[0], 1), self.sub(f[1], 2)))

    def observe(self, n, i, f):
        return self.pick(n, i, tuple(self.delay(max(0, n-i-1), v) for v in f))

    def page(self, n, instruction, outputs):
        f = tuple(map(self.text, outputs))
        if type(instruction) is bool:
            return self.delay(n, f[instruction])
        if (not isinstance(instruction, tuple) or len(instruction) != 2 or
                any(type(x) is not int or x < 0 for x in instruction)):
            raise ValueError('expected a Boolean or a pair of nonnegative indices')
        i, j = sorted(instruction)
        if i == j:
            return self.observe(n, i, f[::-1])
        return self.pick(n, i, tuple(self.observe(max(0, n-i-1), j-i-1, (f[1], f[not b]))
                                      for b in (False, True)))

    def program(self, gates, outputs=STOP):
        if not gates:
            raise ValueError('at least one output gate is required')
        prefix = [self.page(i, g, STORE) for i, g in enumerate(gates[:-1])]
        result = self.page(len(gates)-1, gates[-1], outputs)
        suffix = [self.page(i, g, RESET) for i, g in enumerate(gates[:-1])]
        return self.pool.join(*prefix, result, *reversed(suffix))

    def install(self, gates, marker=False):
        p = self.program(gates, RESULT if marker else STOP)
        if marker:
            p = self.pool.pair(p, self.text('1'))
        raw, _, fill = binary_encoder(self.pool)
        return raw, raw.join(fill(p), raw.literal('0'))


class Report(NamedTuple):
    bits: int
    sweeps: int
    commands: int
    queue: str


def run(gates, marker=False, literal=False):
    """No circuit oracle is consulted. Run only the five binary appendants."""
    raw, root = Circuit().install(gates, marker)
    bits = raw.length[root]
    sweeps = 10*(len(gates)-1)+(2 if marker else 1)
    if literal:
        count, result = replay(raw.bits(root), sweeps)
    else:
        count = 0
        for _ in range(sweeps):
            length = raw.length[root]
            raw, root = raw.sweep(root, count % 5)
            count += length
        if raw.length[root] > 5:
            raise AssertionError("wrong final length")
        result = raw.bits(root)
    return Report(bits, sweeps, count, result)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('gates', type=literal_eval, help='e.g. [True,False,(0,1)]')
    parser.add_argument('--literal', action='store_true', help='expand every bit and execute directly')
    parser.add_argument('--marker', action='store_true', help='use the terminal five-bit display')
    args = parser.parse_args()
    print(run(args.gates, args.marker, args.literal))


if __name__ == '__main__':
    main()
