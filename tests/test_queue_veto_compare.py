from itertools import product
import unittest

from research.queue_veto.compare.queue_veto_compare import short_check


class CompareTests(unittest.TestCase):
    def test_independent_pins(self):
        for n in range(3):
            words = ["".join(bits) for bits in product("01", repeat=n)]
            for u, v in product(words, repeat=2):
                _, event = short_check(u, v)
                self.assertEqual(event is not None, u == v)

    def test_persistent_failure(self):
        _, event = short_check("0101", "1101")
        self.assertIsNone(event)
