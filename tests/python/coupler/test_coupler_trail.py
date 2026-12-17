import unittest
from itertools import product

from research.coupler.trail.coupler_trail import check, prepared


class TrailTests(unittest.TestCase):
    def test_all_through_four(self):
        for n in range(5):
            for a, b in product("01", repeat=2):
                runs = [check(a+b+"".join(v)) for v in product("01", repeat=n)]
                self.assertEqual(len({v.launch for v in runs}), 2**n)
                self.assertEqual(len({v.reception for v in runs}), 2**n)
                self.assertEqual(len({v.echoes for v in runs}), 1)
                self.assertEqual({v.first_empty for v in runs},
                                 {None if a == b else 270*n+82+15*int(a)})
                self.assertEqual({v.earlier_writes for v in runs}, {10*n})

    def test_long(self):
        for pair in ("00", "10", "11"):
            v = check(pair+"01010"*5)
            self.assertEqual(v.command, 6567)
            self.assertEqual(v.first_miss is None, pair[0] == pair[1])

    def test_delay(self):
        for bits in ("10001", "001011", "111111", "01"):
            p, q = check(bits), check(bits, 193)
            self.assertEqual(p.echoes+33*193, q.echoes)
            self.assertEqual(p.sample, q.sample)
            self.assertLess(p.sample, p.reception)

    def test_independent_terms(self):
        for w in ("", "01", "10001", "11111"):
            def d(x, y):
                return prepared(x+y+w, 0)[1]
            self.assertEqual(d("0", "0")+d("1", "1"), d("0", "1")+d("1", "0"))

    def test_short(self):
        with self.assertRaises(ValueError):
            check("0")


if __name__ == "__main__":
    unittest.main()
