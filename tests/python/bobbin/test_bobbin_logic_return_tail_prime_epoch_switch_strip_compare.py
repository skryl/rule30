"""Unary coordinates, a one-cell comparison and the subsequent conditional write."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare as compare


class StripCompareTest(TestCase):
    def test_independent_sides(self):
        for a, b in product(range(4), repeat=2):
            row = compare.layout(a, b, 0, 0, "0010")
            left = compare.layout(a, b+1, 0, 1, "0101")
            right = compare.layout(a+1, b, 1, 0, "0010")
            pins = compare.layout(a, b, 1, 1, "0010")
            self.assertTrue(all(row[i] == left[i] for i in range(-224, 3)))
            self.assertTrue(all(row[i] == right[i] for i in range(3, 150)))
            self.assertEqual([i for i in range(-224, 150) if row[i] != pins[i]],
                             [-48*a, 12+24*b])

    def test_reader_ignores_all_later_values(self):
        self.assertIsNone(compare.latch(["011"]*20))
        for code in ("00", "10", "11"):
            for bit in (0, 1):
                trace = ["011"]*9 + [code + str(bit), "111", "000"]
                self.assertEqual(compare.latch(trace), (76, code, bit))

    def test_every_order_and_pin(self):
        for a, b, s, d in product(range(4), range(4), range(2), range(2)):
            v = ("", "0", "010101", "1001011")[(a+b+s+d) % 4]
            _, tick, code, bit, out, size = compare.replay(a, b, s, d, v)
            self.assertEqual(tick, 48*min(a, b)+4)
            self.assertEqual(code, "00" if a < b else "10" if a == b else "11")
            self.assertEqual(bit, a < b if s else a == b)
            self.assertEqual(out, 0 if a < b else d if a == b else 1-d)
            self.assertEqual(size, len(v)+72*min(a, b)+12)

    def test_delayed_decision(self):
        for a, b in ((65, 64), (64, 64), (64, 67)):
            _, tick, _, bit, out, _ = compare.replay(a, b, 0, 1, "010101")
            self.assertEqual((tick, bit, out), (3076, a == b, a == b))
