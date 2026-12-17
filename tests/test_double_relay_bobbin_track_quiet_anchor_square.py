import unittest
from itertools import product

from research.double_relay_bobbin_track.quiet_anchor_square.double_relay_bobbin_track_quiet_anchor_square import (
    Gate, TWO, branch, choose, physical, reduced, room, words
)


class AnchorSquareTest(unittest.TestCase):
    def test_nonlinear(self):
        for n in range(3):
            for j, k in product(range(n+1), repeat=2):
                for a, b in TWO:
                    gate = Gate(j, k, a, b)
                    for w in words(n):
                        inputs = {p: branch(gate, w, *p) for p in TWO}
                        self.assertEqual({v.k for v in inputs.values()}, {112*(n+3)})
                        self.assertEqual(len({v.initial for v in inputs.values()}), 4)
                        self.assertEqual([p for p, v in inputs.items() if not v.generated], [(a, b)])
                        self.assertEqual(inputs[1-a, 1-b].generated, "101101"*2)
                        self.assertEqual(sorted(v.appendant for v in inputs.values()), [0, 32, 32, 32])

    def test_dominant_slopes(self):
        # The two coordinate translations here are 1 and 2. Dependence
        # on the final coordinates can have any shape.
        for p in (4, 8):
            for code in range(1 << p):
                def f(i, x):
                    u = int(x[2:], 2)
                    v = i+int(x[0])+2*int(x[1])+u**2+code*u
                    return ((code >> (v % p)) ^ (v//p)) & 1
                tick, gate, labels = choose(4, p, f)
                self.assertLessEqual(tick, 2*p)
                self.assertGreater(len(labels), 0)
                for label in labels:
                    for x, y in TWO:
                        self.assertEqual(f(tick, gate.vector(label, x, y)),
                                         bool(gate.weight(x, y)))

    def test_rate(self):
        for r in range(1024):
            n = room(r)
            self.assertGreaterEqual(1 << (n+1), (32*(n+1)**2) << r)

    def test_physical(self):
        records = list(physical())
        self.assertEqual(len(records), 12)
        self.assertEqual({v[2] for v in records}, {"01010", "11011", "11110"})
        for i, gate, _, x, y, result in records:
            self.assertEqual((i, gate), (0, Gate(0, 0, 0, 0)))
            self.assertEqual(result.report, (129, 6679, int(not (x or y))))
            self.assertEqual(result.capture, (257, 6807, int(x or y)))
            self.assertEqual((result.first, result.forced),
                             (None, 17289) if x or y else (17289, None))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            branch(Gate(3, 0, 1, 0), "00", 0, 1)
        with self.assertRaises(ValueError):
            choose(2, 1, lambda i, x: 1)
        with self.assertRaises(ValueError):
            list(reduced(3, 2))
        with self.assertRaises(ValueError):
            room(-1)


if __name__ == "__main__":
    unittest.main()
