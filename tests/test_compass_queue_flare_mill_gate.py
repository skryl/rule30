import unittest
from itertools import product

from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, PROGRAM, install as first_only
from research.compass_queue.flare_mill_gate.compass_queue_flare_mill_gate import endpoints, gate, install, replay, source, taps
from research.general.orbits.orbits import sample


CORNERS = tuple(product(range(2), repeat=2))


class MillGate(unittest.TestCase):
    def test_two_mark_classification(self):
        for m in range(50):
            for a, b in CORNERS:
                w = endpoints(m, a, b)
                self.assertEqual(taps(w), (m, a, b))
                self.assertEqual(len(w), 19+5*m)
                self.assertEqual(source(w) is not None,
                                 (a != b) if m % 5 < 2 else bool(a or b))
            w = endpoints(m, 1, 1)
            rounds = 3*m+16+3*m//5
            self.assertEqual(list(PROGRAM.states(w, 5*rounds))[-1],
                             (0, "0"*(3*m % 5)+"00000111100000"))

    def test_obstruction(self):
        w = endpoints(0, 1, 1)
        hit = endpoints(0, 1, 0)
        self.assertIsNone(source(w))
        self.assertIsNotNone(source(hit))
        expected = 39+572*13
        windows = [(t, 2, 1) for t in range(expected+1)]
        x = "".join(sample(first_only(w), windows)[1])
        y = "".join(sample(first_only(hit), windows)[1])
        self.assertEqual(x, y)
        self.assertEqual(x.find("00"), expected-1)
        self.assertIsNone(replay(w).first)

    def test_independent_inputs(self):
        for m in range(5):
            for k in (0, 1, 3):
                for a, b in CORNERS:
                    x = install(endpoints(m, a, b), k)
                    start = 24+286*k
                    self.assertEqual((x.start, len(x.data), len(x.left), len(x.right)),
                                     (start, 3, 143, 143))
                    for i, j, d in ((1-a, b, 0 if m < 2 else 2), (a, 1-b, 1)):
                        y = install(endpoints(m, i, j), k)
                        self.assertEqual([t for t in range(-10, start+150) if x[t] != y[t]],
                                         [start+d])

    def test_every_corner(self):
        for m in range(5):
            for a, b in CORNERS:
                w = endpoints(m, a, b)
                x = replay(w)
                y = replay(w, toggle=True)
                self.assertEqual(x.edits, ())
                self.assertEqual(y.edits, ((15, 20),))
                self.assertEqual(x.control, y.control)
                self.assertEqual((x.first, y.first), (None, 50) if x.control else (50, None))
                self.assertEqual(x.column[:50], y.column[:50])
                self.assertEqual(x.column[50], str(x.control))

    def test_delayed_and_distant(self):
        for m in (0, 3):
            for a, b in CORNERS:
                w = endpoints(m, a, b)
                x = replay(w, 1, wait=31, toggle=True)
                self.assertEqual(x.edits[-1], (356, 306))
                self.assertEqual(x.column[:341], BEAT*31)
                self.assertEqual(x.column[341:], replay(w, 1, toggle=True).column)
                self.assertEqual(x.first, 963 if x.control else None)
        w = endpoints(2, 1, 1)
        self.assertEqual(replay(w, wait=2, backend="python"), replay(w, wait=2))

    def test_whole_row_exchange(self):
        for m in (0, 1):
            for a, b in CORNERS:
                w, v = endpoints(m, a, b), endpoints(m, 1-a, b)
                for n in (0, 2):
                    x, y = gate(w, n), gate(v, n)
                    anchor = 9+13*n
                    self.assertEqual(x.start, anchor+6)
                    self.assertEqual([j for j in range(anchor, anchor+28) if x[j] != y[j]],
                                     [anchor+9])
                    first = [(2, anchor-5, 40)]
                    z, u = sample(x, first)[1][0], sample(y, first)[1][0]
                    self.assertEqual([j for j in range(40) if z[j] != u[j]], [16])
                    q = replay(w, n, whole=True, toggle=True)
                    self.assertEqual(q.column, replay(v, n, whole=True).column)
                    self.assertEqual(q.first, 39+26*n if a == b else None)

    def test_limits(self):
        for w in ("", "01110", "0"*19, endpoints(0, 1, 0)+"1"):
            with self.assertRaises(ValueError):
                install(w)
        with self.assertRaises(ValueError):
            gate(endpoints(2, 0, 1))
        with self.assertRaises(ValueError):
            replay(endpoints(1, 1, 1), wait=1, whole=True)
        with self.assertRaises(ValueError):
            replay(endpoints(1, 0, 1), wait=-3)


if __name__ == "__main__":
    unittest.main()
