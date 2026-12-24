"""A two-bit word operation verified against unmodified physical Rule 30."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_scan as scan
from research.general.rule30.rule30 import Row


class ScanTest(TestCase):
    def test_every_small_word(self):
        for c, a, b, x, y in product(range(2), repeat=5):
            w = [(a, b), (x, y)]
            self.assertEqual(scan.undo(scan.sweep(w, c), c), w)
            self.assertEqual(scan.sweep(scan.undo(w, c), c), w)
            row = scan.install(w, c, west='101')
            self.assertEqual((len(row.data), row.start), (5, -5))
            other = scan.install(w, 1-c, west='101')
            self.assertEqual(row.data[:-1], other.data[:-1])
            _, raw = scan.replay(row, c, w, 16)
            self.assertEqual(raw[0], raw[16])
            self.assertEqual(raw[0][0], raw[4][0])

    def test_single_bit(self):
        blank = [(0, 0)]*64
        self.assertEqual(scan.sweep(blank), [(1, 0)]*64)
        _, raw = scan.replay(Row('1', -1), 1, blank, 128)
        for gap in range(1, 65):
            for t in (0, 3, 64):
                self.assertNotEqual(raw[t][:gap], raw[t+gap][:gap])
        for n in range(4):
            for t in range(64):
                self.assertEqual(raw[t][:n], raw[t+4**n][:n])
