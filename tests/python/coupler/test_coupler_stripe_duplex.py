import unittest
from itertools import product

from research.coupler.stripe_duplex.coupler_stripe_duplex import compare, install, replay


class DuplexTests(unittest.TestCase):
    def test_pins(self):
        for a, b in product(range(4), repeat=2):
            x = install(compare(a, b, 4))
            base = install("0000")
            self.assertEqual([i for i in range(1, len(x.data)+1) if x[i] != base[i]],
                             sorted((29+12*a, 30+12*b)))

    def test_all_commands(self):
        for row in product("0123", repeat=3):
            program = "".join(row)
            if program != "000":
                _, enclosed = replay(program)
                _, opened = replay(program, False)
                self.assertEqual(opened, enclosed)

    def test_unequal_and_equal(self):
        for a, b in ((0, 0), (0, 4), (4, 0), (7, 3), (8, 8), (16, 19)):
            _, result = replay(compare(a, b))
            self.assertEqual(result[0], 12+6*min(a, b))
            self.assertEqual(result[2], 4 if a < b else 6 if b < a else 8)

    def test_open_empty(self):
        for program in ("", "0", "00000"):
            self.assertIsNone(replay(program, False, extra=60)[1])
