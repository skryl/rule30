import unittest
from itertools import product

from research.watch_head_canal.harbor import watch_head_canal_harbor as harbor


class HarborTests(unittest.TestCase):
    def test_three_rows(self):
        harbor.checks()
        self.assertEqual([harbor.suffix(k) for k in harbor.KEYS],
                         [0x161dc2988, 0x161dc298d, 0x161dc2989])
        a, x, y = map(harbor.install, harbor.KEYS)
        self.assertEqual([i for i in range(75) if a[i] != y[i]], [42])
        self.assertEqual([i for i in range(75) if a[i] != x[i]], [42, 44])
        for n in range(1, 6):
            for u in product("01", repeat=n):
                self.assertEqual(harbor.install("".join(u)), harbor.install(u[0]))
        with self.assertRaises(ValueError):
            harbor.install("2")

    def test_meaning(self):
        self.assertEqual(harbor.expected("", 0, 0), (0, 0, 1))
        self.assertEqual(harbor.expected("0", 0, 0), (1, 1, 0))
        self.assertEqual(harbor.expected("1", 0, 0), (0, 1, 0))
        with self.assertRaises(ValueError):
            harbor.replay("1", 2, 0)

    @unittest.skipUnless(harbor.EXE.is_file(), "make orbit_fast")
    def test_all_histories(self):
        for key in harbor.KEYS:
            pairs = set()
            for v, w in product((0, 1), repeat=2):
                target = harbor.expected(key, v, w)
                for backend in ("scalar", "auto"):
                    self.assertEqual(harbor.replay(key, v, w, backend)[1], target)
                pairs.add(target[:2])
            self.assertEqual(pairs, set(product((0, 1), repeat=2)))


if __name__ == "__main__":
    unittest.main()
