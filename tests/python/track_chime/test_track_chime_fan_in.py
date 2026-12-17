import unittest
from itertools import product

from research.track_chime.fan_in.track_chime_fan_in import core, digits, install, powers, replay, terminal


class FanInTests(unittest.TestCase):
    def test_size(self):
        for n in range(35):
            b, r = powers(n)
            self.assertGreaterEqual(b, 548*n+561)
            self.assertGreater(r, 3*n)
            self.assertLess(b, 4*(548*n+561))
            self.assertLess(r, 4*(3*n+1))
        self.assertEqual(len(digits("0000")), 1306397)

    def test_empty(self):
        self.assertFalse(terminal(""))
        self.assertIsNone(replay("")[1])

    def test_disjoint(self):
        n = 3
        zero = install("0"*n)
        used = set()
        for i in range(n):
            row = install("0"*i+"1"+"0"*(n-i-1))
            self.assertEqual((row.left, row.right, row.start, len(row.data)),
                             (zero.left, zero.right, 15, len(zero.data)))
            diff = [j+15 for j, pair in enumerate(zip(zero.data, row.data)) if pair[0] != pair[1]]
            self.assertEqual(diff[:2], [101+548*i, 461+548*i])
            self.assertEqual(len(diff), 2+powers(n)[0])
            self.assertFalse(used.intersection(diff))
            used.update(diff)

    def test_all_subsets(self):
        arrivals = [344, 2190, 4070, 5947]
        for t in product("01", repeat=4):
            word = "".join(t)
            hit = word.find("1")
            self.assertEqual(terminal(word), hit >= 0)
            self.assertEqual(replay(word)[1], arrivals[hit] if hit >= 0 else None)

    def test_projection(self):
        for word in ("0", "11", "101", "0001", "01010", "111111"):
            _, r = powers(len(word))
            self.assertEqual(core(word), "0"*(2*r+3*word.count("1"))+"1"+"0"*(3*r-1))


if __name__ == "__main__":
    unittest.main()
