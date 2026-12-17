import unittest
from itertools import product

from research.moving_reel.thread_pair.moving_reel_thread_pair import install, replay, wire


class ThreadPairTest(unittest.TestCase):
    def test_input_cells(self):
        seed = install(0, 0, 5)
        for a, b in product(range(2), repeat=2):
            row = install(a, b, 5)
            self.assertEqual([j for j in range(seed.start, 80) if row[j] != seed[j]],
                             [1]*b+[5]*a)
            self.assertEqual((row[5], row[1]), (a, b))

    def test_all_pairs(self):
        for a, b in product(range(2), repeat=2):
            r = replay(a, b, 30, trace=True)
            self.assertEqual(r.pins, f"{a}{b}"*15)
            self.assertEqual(r.taps, r.pins)
            self.assertEqual(r.duals, f"{1-a}{1-b}"*15)

    def test_affine_deliveries(self):
        for a, b, i in product(range(2), range(2), range(3)):
            u, v = wire(4, 7, i)
            self.assertEqual((u, v), (14, 50+2*i))
            outcomes = set()
            for x, y in product(range(2), repeat=2):
                edits = [k for k, flag in [(u, x), (u+1, y)] if flag]
                r = replay(a, b, v+2, edits=edits)
                self.assertEqual(r.taps[u:u+2], f"{a}{b}")
                self.assertEqual(r.pins[v:v+2], f"{a^x}{b^y}")
                outcomes.add(r.pins[v:v+2])
            self.assertEqual(len(outcomes), 4)

    def test_arbitrary_diagnostics(self):
        edits = [0, 1, 3, 4, 5, 7, 8]
        a = replay(1, 1, 12, edits=edits, trace=True)
        b = replay(1, 1, 12, "python", edits=edits)
        self.assertEqual(a[1:], b[1:])
        self.assertEqual(a.records[:3], (3, 4, 0))
        for k in range(10):
            self.assertEqual(int(a.pins[k+2]), int(a.taps[k]) ^ (k in edits))

    def test_bounds(self):
        for args in [(0, 1, 0), (1, 1, 4)]:
            with self.assertRaises(ValueError):
                wire(*args)
        with self.assertRaises(ValueError):
            replay(1, 0, 3, edits=[3])
