"""Replay the travelling control word on exact Rule 30 light cones."""

from itertools import product
from unittest import TestCase

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


def prepare(c, x, y, a, b):
    """Offsets from east to west. The two pads are independent of c."""
    i = 2*x + y
    after = (0, 325, 731, 438)[i]
    last = ((0, 5, 7, 6), (5, 0, 7, 0), (5, 6, 3, 0), (7, 0, 5, 6))[i][2*a+b]
    return f'{last:03b}{b}{a}{after:010b}{y}{x}000110{c}'


def windows(row, p, times):
    _, out = sample(row, [(t, p-t-3, 4) for t in times])
    return out


class MarkerTest(TestCase):
    def test_corridor(self):
        stop = 4096 if EXE.is_file() else 80
        for c in range(2):
            row = Row(f'110{c}', -3, left='0', right='1011000')
            times = range(stop+1)
            self.assertEqual(windows(row, 0, times), [f'110{c ^ (t & 1)}' for t in times])

    def test_two_writes(self):
        times = (0, 4, 5, 6, 7, 10)
        for x, y, a, b in product(range(2), repeat=4):
            words = [prepare(c, x, y, a, b) for c in range(2)]
            self.assertEqual(words[0][:-1], words[1][:-1])
            for c, word in enumerate(words):
                self.assertEqual(len(word), 24)
                self.assertEqual([int(word[-j-1]) for j in (0, 7, 8, 19, 20)], [c, x, y, a, b])
                f = y ^ (c and not x)
                g = b ^ (f and not a)
                expected = [f'110{k}' for k in (c, f, 1-f, f, 1-f, g)]
                for left, right, p in [('0', '0', 0), ('0110', '101', -7), ('1', '1', 10)]:
                    row = Row(word, p-23, left=left, right=right)
                    self.assertEqual(windows(row, p, times), expected)
