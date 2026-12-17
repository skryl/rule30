import unittest
from itertools import product

from research.coupler.crown.coupler_crown import check, depth, short


class CrownTests(unittest.TestCase):
    def test_exhaustion_and_loop(self):
        for bits, first, loop in (("00", None, (53, 10)), ("01", 254, None),
                                  ("10", 264, None), ("11", None, (0, 5))):
            v = check(bits)
            self.assertEqual((v.first_empty, v.loop), (first, loop))
            self.assertEqual(v.head, int(bits[0] == bits[1]))
            self.assertEqual(v.first_miss is None, first is None)

    def test_independent_spacers(self):
        for r in (0, 1, 10**50):
            self.assertEqual(depth(1, 0, r)-depth(0, 0, r),
                             depth(1, 1, r)-depth(0, 1, r))
            for pair in product("01", repeat=2):
                bits = "".join(pair)
                a, b = check(bits), check(bits, r)
                self.assertEqual(b.copies, a.copies+33*r)
                self.assertEqual(b.contact, a.contact+33*(r << 262))
                self.assertLess(a.sample, b.contact)

    def test_terminal(self):
        for pair in product("01", repeat=2):
            v = check("".join(pair))
            run, veto = short(v)
            self.assertEqual(run.first_change is None, v.first_miss is None)
            self.assertNotEqual(run.first_change, veto.first_change)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            check("000")
        with self.assertRaises(ValueError):
            check("11", -1)


if __name__ == "__main__":
    unittest.main()
