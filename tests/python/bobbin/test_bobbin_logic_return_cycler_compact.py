import unittest
from itertools import product

from research.bobbin.logic_return.bobbin_logic_return_cycler_compact import (
    CODE, FINAL, INITIAL, PATH, UNIT, Report, decode, encode, replay,
)
from research.bobbin.logic_return.bobbin_logic_return_cycler_relay import block


class TestCompact(unittest.TestCase):
    def test_divider_and_suffix(self):
        self.assertEqual(block(PATH, UNIT*25), (PATH, UNIT*2))
        self.assertEqual(block(PATH, UNIT+INITIAL), (PATH[1:]+"4", FINAL))

    def test_zero_and_wrap(self):
        self.assertEqual(replay(0), Report(164, 3382, True, (0, 1), "0010100"))
        self.assertEqual(replay(25), Report(9539, 43652, False, (0, 1), "0010100"))

    def test_all_codes(self):
        self.assertEqual(len(set(CODE)), 25)
        self.assertEqual({decode(*p) for p in product(range(5), repeat=2)}, set(range(25)))
        for n in range(51):
            r = replay(n)
            self.assertEqual(r.bits, 375*n+164)
            self.assertEqual(r.zero, n == 0)
            self.assertEqual(decode(*r.phases), n % 25)
            self.assertEqual(r.lights, CODE[n % 25])

    def test_domain(self):
        with self.assertRaises(ValueError):
            encode(-1)
