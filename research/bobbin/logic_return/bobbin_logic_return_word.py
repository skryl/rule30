"""Rewrite a binary register under live control and read it in the same source."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_program import (
    BACK, CALLER, EAST, PATH, REPLY, WEST, Compiler,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE

INTO = '0001121122300322220431431000300001111'
OUT = '10013313311142234100002221212111010000'
WINDOW = ('0000104', '1000401')


def path(first, second):
    return tuple('0'*14+window+tail.ljust(29, '0')
                 for window, tail in zip(WINDOW, (first, second)))


TRANSFORM = path('430', '44440')
FILTER = path('13', '14')
PROBE = ('033', '333', '')


def check(word):
    if set(word) - {'0', '1'}:
        raise ValueError('expected a binary word')


def events(bits, remaining=0):
    """Low quinary digit first. Digits need only take the values 0 and 1."""
    check(bits)
    if remaining < 0:
        raise ValueError('negative suffix')
    n = remaining
    for b in bits[::-1]:
        n = 5*n + int(b)
    return n


def evolve(word, bits):
    """Independent reference model. Neither installation nor replay uses it."""
    check(word)
    check(bits)
    for b in bits:
        row = ('01', '0') if b == '0' else ('1', '10')
        word = ''.join(row[int(x)] for x in word)
    return word


class Memory(Compiler):
    def route(self, phases, a, c):
        spec = ((14, CALLER, phases, WEST, INTO),
                (14, phases, PATH, OUT, EAST),
                (13, REPLY, REPLY, WEST, BACK))
        return tuple(self.edge(*args, u, v) for args, u, v in zip(spec, a, c))

    def steps(self, k):
        if k < 0:
            raise ValueError('negative length')
        controller = tuple(map(self.text, PROBE))
        for _ in range(k):
            controller = self.route(TRANSFORM, controller, controller)
        return controller

    def query(self, controllers):
        """A menu of four next controllers indexed by address and answer."""
        a, c = (self.read('x', *row) for row in controllers)
        return self.route(FILTER, self.read('x', a, a), self.read('x', c, c))

    def layout(self, banks, word, n, records=False):
        check(word)
        if n < 0:
            raise ValueError('negative count')
        p = self.pool
        codes = ('0', '2') if not records else ('00000', '22222')
        first = self.text(''.join(codes[int(b)] for b in word))
        node = p.join(banks[0], first, banks[1], p.copies(p.leaf('0'), n), banks[2])
        raw, _, fill = binary_encoder(p)
        return raw, fill(node)


class Report(NamedTuple):
    length: int
    commands: int
    sweeps: int
    highs: tuple[int, ...]
    phase: int
    appendant: str


def run(word, bits, remaining=0):
    memory = Memory()
    banks = memory.steps(len(bits))
    raw, node = memory.layout(banks, word, events(bits, remaining))
    size = raw.length[node]
    t = 0
    k = 50*len(bits)
    for step in range(k+3):
        if step == k:
            if raw.length[node] > 1_000_000:
                raise ValueError('use a smaller run to inspect the terminal register')
            state = scan(t, raw.bits(node))
            if state.write != 0:
                raise AssertionError('unexpected cursor at probe')
        width = raw.length[node]
        raw, node = raw.sweep(node, t % 5)
        t += width
    if not raw.bits(node).startswith('1'):
        raise AssertionError('expected a high at the next command')
    return Report(size, t, k+3, state.ones, t % 5, TABLE[t % 5])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--word', default='01')
    parser.add_argument('--bits', default='101')
    args = parser.parse_args()
    report = run(args.word, args.bits)
    out = evolve(args.word, args.bits)
    expected = PROBE[0]+out.replace('1', '2')+PROBE[1]
    if (report.highs != tuple(map(int, expected)) or report.phase != out.count('1') % 5):
        raise AssertionError('replay diverged from the substitution model')
    print(args.word, args.bits, out, report)


if __name__ == '__main__':
    main()
