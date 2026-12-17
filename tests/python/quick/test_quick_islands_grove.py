import unittest
from itertools import product

from research.quick.islands.quick_islands import loader
from research.quick.islands_grove.quick_islands_grove import coded, paired, replay, source, tape


class IslandsGrove(unittest.TestCase):
    def test_small_fifos(self):
        for depth in range(3):
            for m in range(6):
                for symbols in product("01T", repeat=m):
                    letters = "".join(symbols)
                    q = source(depth, letters)
                    j, parity = q.ready, False
                    expected = []
                    for i, a in enumerate(letters):
                        if a == "1":
                            parity = not parity
                            j += 5
                        elif a == "T":
                            expected.append((j+9, i, parity))
                            j += 10
                    self.assertEqual(q.trials, tuple(expected))

    def test_routes(self):
        pairs = ("0101", "1011")
        base = loader(coded(1, paired(*pairs)))
        for side in (0, 1):
            for i in range(4):
                other = list(pairs)
                w = other[side]
                other[side] = w[:i]+str(1-int(w[i]))+w[i+1:]
                u = coded(1, paired(*other))
                ops = loader(u)
                self.assertEqual(len(ops), len(base))
                self.assertEqual([j for j, a in enumerate(ops) if a != base[j]],
                                 [len(u)+2+4*(3*i+side)])

    def test_live(self):
        for depth in range(4):
            letters = paired("1101", "1101")
            self.assertEqual(source(depth, letters).marks, ())
        q, r = replay(0, "11T", flip=1)
        self.assertEqual(q.marks, ())
        self.assertEqual(r.reports, ())
        self.assertEqual(r.edited, (8477,))

    def test_pair_replay(self):
        q, r = replay(1, paired("111", "101"), flip=0)
        self.assertEqual((q.ready, q.stock), (895, 63))
        self.assertEqual(q.trials, ((914, 2, False), (929, 5, True), (949, 8, True)))
        self.assertEqual(r.reports, (18077, 20957))
        self.assertEqual(r.edited, (15197,))

    def test_bad_input(self):
        for a, b in (("1", "00"), ("q", "1")):
            with self.assertRaises(ValueError):
                paired(a, b)
        for depth, letters in ((-1, ""), (1, "2")):
            with self.assertRaises(ValueError):
                tape(depth, letters)
        with self.assertRaises(ValueError):
            replay(0, "1T", flip=2)


if __name__ == "__main__":
    unittest.main()
