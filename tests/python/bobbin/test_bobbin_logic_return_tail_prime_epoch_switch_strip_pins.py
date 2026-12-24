"""Raw data from both pins on the ordinary moving strip."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_pins as pins


class StripPinsTest(TestCase):
    def test_independence(self):
        for k in (0, 1, 300):
            common = pins.initial(k, 0, 0, "0100")
            for b, q in product((0, 1), repeat=2):
                word = pins.initial(k, b, q, "0100")
                changed = [i for i, (x, y) in enumerate(zip(common, word), 1) if x != y]
                self.assertEqual(changed, [24 * k + 46] * b + [24 * k + 49] * q)

    def test_logic_and_move(self):
        table = {
            (0, 0): ("0010111", 4),
            (1, 0): ("0010110", 4),
            (0, 1): ("0111010", 7),
            (1, 1): ("0011101", 8),
        }
        for k, payload in ((0, ""), (1, "110010"), (5, "0001001")):
            for (b, q), result in table.items():
                _, t, bits, delay = pins.replay(k, b, q, payload)
                self.assertEqual(t, 12 * k + 27)
                self.assertEqual((bits, delay), result)
