"""Literal packets and the complete returned suffix on exact Rule 30 cones."""

from itertools import product
from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


def station(c, x, y, suffix):
    # Input slice, increasing physical site order. Each packet is
    # x,y,x XOR y,x,y when read from the east side of the word.
    width = 4+len(suffix)
    d = 4 if width == 4 else 1 << width
    packet = f'{y}{x}{x ^ y}{y}{x}'
    return d, suffix+packet+'0'*(2*d-5)+f'110{c}'


def gate(c, x, y):
    return y ^ (c and not x)


class StationTest(TestCase):
    def test_one_packet(self):
        for c, x, y in product(range(2), repeat=3):
            d, word = station(c, x, y, '')
            self.assertEqual((d, len(word)), (4, 12))
            row = Row(word, 1-len(word), left='101', right='010')
            _, out = sample(row, [(d, -d-3, 4)])
            self.assertEqual(out, [f'110{gate(c, x, y)}'])

    def test_arbitrary_suffix(self):
        for c, x, y in product(range(2), repeat=3):
            for suffix in ('0110', '1001'):
                d, word = station(c, x, y, suffix)
                self.assertEqual((d, len(word)), (256, 520))
                row = Row(word, 1-len(word), left='10001', right='100')
                _, out = sample(row, [(d, -d-7, 8)])
                self.assertEqual(out, [suffix+f'110{gate(c, x, y)}'])

    @skipUnless(EXE.is_file(), 'build orbit_fast for full two-packet replay')
    def test_all_two_packet_runs(self):
        for c, x, y, a, b in product(range(2), repeat=5):
            last, tail = station(0, a, b, '')
            first, word = station(c, x, y, tail[:-4])
            self.assertEqual((first, last, len(word)), (4096, 4, 8204))
            self.assertEqual([int(word[-j-1]) for j in (0, 8191, 8192, 8199, 8200)],
                             [c, x, y, a, b])
            row = Row(word, 1-len(word), left='1001', right='10110')
            _, out = sample(row, [(4096, -4096-11, 12), (4100, -4100-3, 4)])
            f = gate(c, x, y)
            g = gate(f, a, b)
            self.assertEqual(out, [tail[:-4]+f'110{f}', f'110{g}'])
