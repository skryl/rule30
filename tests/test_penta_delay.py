from itertools import product
import unittest

from research.general.orbits.orbits import EXE
from research.penta.delay.penta_delay import board, replay, span
from research.compass.four_signed.compass_four_signed import INVERSE_EXE


class TestPentaDelay(unittest.TestCase):
    def test_all_residues(self):
        for a, lag, value, change in product(range(5, 9), range(6, 16), (0, 1), (False, True)):
            n = a+lag
            result = replay(a, n, value, flip=change, east="110101100010101")
            self.assertEqual(result[2], str(value ^ change)+"01011000")

    def test_same_west(self):
        low = board(6, 15, 0)
        high = board(6, 15, 1)
        self.assertEqual([i for i in range(-900, 12) if low[i] != high[i]], [7])

    def test_cost(self):
        for n in range(5, 124):
            self.assertEqual(len(span(n)), n)
        with self.assertRaises(ValueError):
            span(4)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "large native replay")
    def test_drum(self):
        for b, edit in product((0, 1), (False, True)):
            source, target, record = replay(418, 1835, b, flip=edit)
            self.assertEqual((source, target), ((16310, -7525), (71565, -33031)))
            self.assertEqual(record, str(b ^ edit)+"01011000")
