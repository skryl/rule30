import unittest
from itertools import product
from math import lcm

from research.double_relay_bobbin_track.post_foldback.double_relay_bobbin_track_post_foldback import Tail, history, limit, previous


class FoldbackTests(unittest.TestCase):
    def test_forward_check(self):
        for n in (1, 2, 5):
            for p in range(1, 7):
                for w in product("01", repeat=p):
                    y = Tail(("10"*n)[:n], "".join(w))
                    for pair in range(4):
                        x = previous(y, pair)
                        self.assertEqual(x.bit(0), pair//2)
                        end = max(n, len(x.prefix))+lcm(p, len(x.loop))+1
                        for j in range(end):
                            right = (pair & 1) if j == 0 else x.bit(j-1)
                            self.assertEqual(x.bit(j+1) ^ (x.bit(j) | right), y.bit(j))

    def test_four_pulls(self):
        for p in range(1, 6):
            for w in product("01", repeat=p):
                y = Tail("", "".join(w))
                for pairs in product(range(4), repeat=4):
                    x = history(y, pairs)[-1]
                    self.assertEqual(limit(y, 4)[1] % len(x.loop), 0)
                    if len(set(w)) > 1:
                        self.assertEqual(4*p % len(x.loop), 0)

    def test_sharp_short_runs(self):
        y = Tail("", "0011")
        self.assertEqual([len(v.loop) for v in history(y, (0, 0, 0))], [4, 8, 8, 16])
        self.assertEqual(limit(y, 3), (132, 16))
        self.assertEqual(history(Tail("", "0"), (3, 0))[-1], Tail("", "010"))

    def test_leading_garbage(self):
        w = Tail("0"*53+"011001110110", "101")
        self.assertEqual(limit(w, 0), (65, 3))
        self.assertEqual(len(history(w, (3, 0, 2, 1)*8)), 33)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            Tail("0", "")
        with self.assertRaises(ValueError):
            Tail("", "0120")
        with self.assertRaises(ValueError):
            previous(Tail("", "00"), 4)
        with self.assertRaises(ValueError):
            Tail("", "1").bit(-1)
        with self.assertRaises(ValueError):
            limit(Tail("", "1"), -1)


if __name__ == "__main__":
    unittest.main()
