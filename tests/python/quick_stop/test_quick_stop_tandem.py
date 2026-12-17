import unittest
from itertools import product

from research.quick_stop.tandem.quick_stop_tandem import SETTLE, corrupt, observe, replay, view


class TandemTests(unittest.TestCase):
    def test_ordinary(self):
        r = replay()
        self.assertEqual(r.writes, (22, 66))
        self.assertEqual((r.empty, r.report), (198, 230))
        self.assertEqual(r.tapes, ("01010", "1010", "01001", "1001", "00101",
                                   "0101", "101", "01", "1", ""))
        _, rows = observe([], 198, "auto")
        for t in (44, 88):
            self.assertEqual(rows[t][23]+rows[t][42], "01")
        self.assertEqual([view(rows[t]).head for t in (110, 132, 154, 176)], [0, 1, 0, 1])

    def test_controls(self):
        for a, b in product((False, True), repeat=2):
            for backend in ("python", "auto"):
                r = replay(a, b, backend)
                self.assertEqual(r.saved, f"{int(a)}{int(b)}")
                self.assertEqual(r.writes, tuple(t for on, t in ((a, 22), (b, 66)) if on))
                self.assertEqual(r.report, 142+44*(a+b))
                self.assertEqual(r.tapes[4], "0"+"01"*(a+b))

    def test_isolation(self):
        _, rows = observe([], 88, "python")
        for t, i in ((22, 26), (66, 23)):
            _, edited = observe([(t, i)], 88, "auto")
            self.assertEqual(rows[:t], edited[:t])
            pre, post = view(rows[t]), view(edited[t])
            self.assertEqual((pre.tape, pre.head), (post.tape, post.head))
            self.assertEqual((pre.write, post.write), (1, 0))

    def test_corruption(self):
        for backend in ("python", "auto"):
            for (t, i), k in SETTLE.items():
                word = ("010" if t == 44 else "001")+("11" if i == 24 else "00")
                self.assertEqual(corrupt(t, i, backend), (word, t+11*k))
        with self.assertRaises(ValueError):
            corrupt(66, 43)
        with self.assertRaises(ValueError):
            corrupt(44, 24, until=100)
