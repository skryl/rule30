from itertools import product
import unittest

from research.general.nand_sweeps.nand_sweeps import encode, replay


class SweepTests(unittest.TestCase):
    def test_all_data_and_changes(self):
        for y, a, b, u, c in product(range(2), repeat=5):
            v, = replay(str(y), str(a), str(b), replace=str(u), controls=str(c))
            self.assertEqual((v.old, v.first, v.second, v.third), (y, y ^ a, y ^ a ^ b, y))
            self.assertEqual((v.test_input, v.test_control, v.test_second), (u, c, u ^ c))
            self.assertEqual((v.control, v.copy), (b, a ^ b))

    def test_independent_pairs(self):
        for y, z, a, b in product(range(2), repeat=4):
            low, high = replay(f"{y}{z}", f"{1-a}{a}", f"{1-b}{b}")
            self.assertEqual((low.old, high.old), (y, z))
            self.assertEqual(low.first != y, a == 0)
            self.assertEqual(high.first != z, a == 1)
            self.assertEqual(low.second != low.first, b == 0)
            self.assertEqual(high.second != high.first, b == 1)
            self.assertEqual((low.third, high.third), (y, z))

    def test_disjoint_inputs(self):
        self.assertEqual(encode("01", "10", "01"),
                         ("10", "01", "00", "00", "10", "00"))

    def test_several_stages(self):
        v = list(replay("1001" * 6, "1010" * 6, "0110" * 6, replace="1100" * 6))
        self.assertEqual(len(v), 24)
        for i, s in enumerate(v):
            self.assertEqual(s.address, -466 * (3 * i + 1) - 251)
            self.assertEqual(s.test_second, s.test_input ^ s.control)

    def test_invalid(self):
        for y, a, b in [("", "", ""), ("11", "0", "1"), ("1", "a", "0")]:
            with self.assertRaises(ValueError):
                list(replay(y, a, b))
