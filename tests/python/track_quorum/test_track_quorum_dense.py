import unittest

from research.compass_queue.overview.compass_queue import encode
from research.general.rule30.rule30 import Program, words
from research.track_quorum.dense.track_quorum_dense import Columns, extend, lineage, marked
from research.track.signal.track_signal import table


class DenseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.program = Program(("0",))
        cls.cols = Columns(cls.program, 3)

    def test_preserved(self):
        for key in ("0", "1", "101"):
            p = Program(tuple(table(key)))
            for w in words(6):
                for phase in range(8):
                    if marked(phase, w):
                        after = w[1:] + (p.rules[phase] if w[0] == "1" else "")
                        self.assertTrue(marked((phase+1) % 8, after))

    def test_dense(self):
        for w in words(6):
            v = extend(w)
            self.assertTrue(v.startswith(w) and marked(0, v))
            self.assertLessEqual(len(v), len(w)+5)
            for key in ("0", "1", "0011"):
                self.assertGreater(lineage(key, w, 96), 0)
        self.assertFalse(marked(0, "00"))

    def test_cone(self):
        for w in words(1):
            row = encode(self.program, w, "python")
            for t, cells in enumerate(row.cone(-1, 1, 35)):
                self.assertEqual(cells, tuple(self.cols.sample(w, t, i)
                                             for i in range(-1, 2)))

    def test_classes(self):
        for n in range(4):
            t = self.cols.taps[3*n]
            histories = {w: self.cols.history(w, t) for w in self.cols.rows}
            self.assertEqual(len(set(histories.values())), 2**(n+1)-1)
            for u in histories:
                for v in histories:
                    self.assertEqual(histories[u] == histories[v], u[:n] == v[:n])

    def test_sharp(self):
        for w in words(2):
            d = self.cols.taps[3*len(w)+2]
            self.assertEqual(self.cols.history(w, d-1), self.cols.history(w+"0", d-1))
            for v in self.cols.rows:
                self.assertEqual(self.cols.history(w, d) == self.cols.history(v, d),
                                 w == v)

    def test_branch(self):
        for time in (None, lambda j: 0, lambda j: 7+3*j):
            for want in words(3):
                w = self.cols.realize(want, time)
                for v in self.cols.rows:
                    if v.startswith(w):
                        got = [self.cols.branch(v, j, None if time is None else time(j))
                               for j in range(len(w))]
                        self.assertEqual(got, list(map(int, want)))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            self.cols.sample("", self.cols.window+1)
        with self.assertRaises(ValueError):
            lineage("0", "0", -1)
        with self.assertRaises(ValueError):
            self.cols.realize("x")


if __name__ == "__main__":
    unittest.main()
