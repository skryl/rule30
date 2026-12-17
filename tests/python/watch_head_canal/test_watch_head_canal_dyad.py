from itertools import product
import unittest

from research.watch_head_canal.dyad import watch_head_canal_dyad as dyad


class DyadTests(unittest.TestCase):
    def test_rotation(self):
        for n in range(1, 6):
            for bits in product("01", repeat=n):
                w = "".join(bits)
                expected = w
                turns = list(dyad.turns(w, 2*n))
                self.assertEqual(len(turns), 2*n+1)
                last = -1
                for t, data in turns:
                    self.assertEqual(data, expected)
                    self.assertGreater(t, last)
                    last = t
                    expected = expected[1:] + str(1-int(expected[0]))
                self.assertEqual(turns[-1][1], w)

    def test_inputs(self):
        for a, b in product((0, 1), repeat=2):
            row = dyad.install(a, b)
            self.assertEqual((row[95], row[92]), (a, b))
            self.assertEqual(len(row.data), 102)
            for other, target in ((dyad.install(1-a, b), 95), (dyad.install(a, 1-b), 92)):
                self.assertEqual((row.left, row.right), (other.left, other.right))
                self.assertEqual([j for j in range(102) if other[j] != row[j]], [target])
        self.assertEqual(dyad.edits(0, 0, 1, 1), ((266, 352), (1330, 1412)))
        with self.assertRaises(ValueError):
            dyad.edits(1, 0, 1, 0)
        with self.assertRaises(ValueError):
            dyad.tape("")

    @unittest.skipUnless(dyad.EXE.is_file(), "make orbit_fast")
    def test_detector(self):
        dyad.check_tail()
        rows = list(dyad.cases())
        self.assertEqual(len(rows), 9)
        for a, b, p, q in rows:
            expected = dyad.expected(a, b, p, q)
            self.assertEqual(any(t < 1330 for t in expected), not (a or p))
            self.assertEqual(any(t >= 1330 for t in expected), not (b or q))
            for engine in ("auto", "scalar"):
                self.assertEqual(dyad.replay(a, b, p, q, engine)[1], expected)


if __name__ == "__main__":
    unittest.main()
