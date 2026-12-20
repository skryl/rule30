"""Binary replay of branching quotient instructions in the five-phase source."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_program import Compiler
from research.bobbin.logic_return.bobbin_logic_return_race import read
from research.bobbin.logic_return.bobbin_logic_return_subst import block
from research.bobbin.logic_return.bobbin_logic_return_tail import JUMP
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_latch import write
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_select import digits
from research.bobbin.logic_return.bobbin_logic_return_tail_resonance_choice import substitute
from research.bobbin.logic_return.bobbin_logic_return_tail_resonance_launch import (
    CURSOR, encode,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State

UNIT = '300000'
FRONT = encode('14111403311221411001440104432000300')
REAR = encode('222301112141032011433332003333030000')+'3333'
TRACK = ('14401031124410441344444444333', '1210021342344443311444330')
TERMINAL = (3, 0)
DURATION = (37, 36)
HISTORY = (
    '334432444140',
    '3324444424441044130',
    '344432344444443241430442214044441144444122444140',
    '32244441444444444444414324444424441044130',
    '33444444434344423022242344444444444144444444444440',
    '32434442444424411133014344444444444440',
)
DROP = JUMP+'20'


class Report(NamedTuple):
    bits: int
    selector: int
    sweeps: int
    commands: int
    state: State


class Quotient(Compiler):
    """Compile branches before attaching a unary register of arbitrary size."""

    def bank(self, g):
        if len(g) != 2:
            raise ValueError('two continuation nodes required')
        both = []
        for b, track in enumerate(TRACK):
            control = str(CURSOR[b])+track[:-1]
            before = str(b)+track[1:]
            word = self.convert(control, before, g[b])
            table = tuple(self.text(block(('', a) if b else (a, ''))) for a in '01234')
            both.append(substitute(self, word, table))
        return self.pool.pair(*both)

    def population(self, n):
        if n < 0:
            raise ValueError('negative population')
        return self.pool.copies(self.text(UNIT), n)

    def literal(self, p, x):
        if p not in range(5):
            raise ValueError('invalid initial phase')
        raw, _, fill = binary_encoder(self.pool)
        return raw, raw.join(fill(x), raw.literal('0'*p))

    def original(self, g, n):
        return self.literal(4, self.pool.join(self.bank(g), self.text(FRONT),
                                             self.population(n), self.text(REAR)))

    def site(self, p, g):
        return self.pool.join(self.text(write(p, 4, REAR)), self.bank(g), self.text(FRONT))

    def entry(self, p, t, n):
        return self.literal(p, self.pool.pair(t, self.population(n)))

    def make(self, b, m, d, t):
        """Clock.make with a common 87-sweep instruction window."""
        if m not in range(7):
            raise ValueError('multiplier must be 0..6, with zero for erase')
        path = HISTORY[m-1] if m else DROP
        route = '1'*(87-DURATION[b]-len(path))+path
        return self.convert(str(TERMINAL[b])+route[:-1], route,
                            self.pool.pair(t, self.population(d)))

    def follow(self, b, route, cursor, node):
        return self.convert(str(TERMINAL[b])+route, route+str(cursor), node)

    def link(self, m, d, q, t, b):
        if m not in range(1, 7) or q not in range(5):
            raise ValueError('expected multiplier 1..6 and successor cursor 0..4')
        x = self.pool.pair(t, self.population(d))
        return self.follow(b, HISTORY[m-1], (q+self.pool.threes[x]) % 5, self.pool.sweep(q, x))

    def finish(self, b, s):
        return self.follow(b, DROP, s.write, self.text(s.ones))


def replay(arms, n):
    """Observe the low digit from the first sweep. The tape evolves unmodified."""
    c = Quotient()
    raw, root = c.original(tuple(c.text(digits(w)) for w in arms), n)
    bits = elapsed = raw.length[root]
    raw, root = raw.sweep(root, 0)
    b = (elapsed+raw.length[root]+2) % 5
    if b > 1:
        raise ValueError('population must be 0 or 1 modulo five')
    for _ in range(DURATION[b]-1):
        size = raw.length[root]
        raw, root = raw.sweep(root, elapsed % 5)
        elapsed += size
    return Report(bits, b, DURATION[b], elapsed, read(raw, root, elapsed))


def conjunction(n):
    """Read N=25k+5b+a with bits a,b. Empty iff both low digits are one."""
    c = Quotient()
    last = c.site(0, (c.make(0, 0, 0, c.text('0')), c.make(1, 0, 0, 0)))
    first = c.site(0, (c.make(0, 5, 0, last), c.make(1, 6, 0, last)))
    raw, root = c.entry(0, first, n)
    bits = raw.length[root]
    elapsed = 0
    for _ in range(175):
        size = raw.length[root]
        raw, root = raw.sweep(root, elapsed % 5)
        elapsed += size
    return bits, elapsed, read(raw, root, elapsed)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('--and-gate', action='store_true',
                        help='run the 175-sweep program for n=25k+5b+a, with bits a,b')
    parser.add_argument('--off', default='021')
    parser.add_argument('--on', default='340')
    args = parser.parse_args()
    print(conjunction(args.n) if args.and_gate else replay((args.off, args.on), args.n))


if __name__ == '__main__':
    main()
