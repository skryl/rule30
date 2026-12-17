import unittest
from itertools import product

from research.moving_reel.thread_trio.moving_reel_thread_trio import ENCODE, install, replay


class ThreadTrioTest(unittest.TestCase):
    def test_input_cells(self):
        base = install(0, 4)
        self.assertEqual(sorted(ENCODE), list(range(8)))
        for n in range(8):
            row = install(n, 4)
            self.assertEqual([j for j in range(base.start, 50) if row[j] != base[j]],
                             [j for i, j in enumerate((-1, 2, 3)) if (n >> i) & 1])

    def test_all_triples(self):
        for a, b, c in product(range(2), repeat=3):
            r = replay(a, b, c, 30, trace=True)
            self.assertEqual(r.pins, f"{a}{b}{c}"*10)
            self.assertEqual(r.taps, r.pins)
            self.assertEqual(r.duals, f"{1-a}{1-b}{1-c}"*10)
            self.assertEqual(r.records[:-3], r.records[3:])
            for s in (1, 2, 3, 4):
                for j in range(8):
                    v = s+3*j
                    self.assertEqual(r.pins[v:v+3], r.pins[s:s+3])

    def test_passive_copy(self):
        for a, b, c in product(range(2), repeat=3):
            plain = replay(a, b, c, 18)
            for k in (0, 1, 2, 8, 17):
                trial = replay(a, b, c, 18, edit=k, trace=True)
                self.assertEqual(trial.pins, plain.pins)
                self.assertEqual(trial.taps, plain.taps[:k+1])
                self.assertEqual(trial.duals, plain.duals[:k+1])
        self.assertEqual(replay(0, 1, 1, 7, edit=1)[1:],
                         replay(0, 1, 1, 7, "python", edit=1)[1:])

    def test_bounds(self):
        with self.assertRaises(ValueError):
            replay(0, 1, 2, 3)
        with self.assertRaises(ValueError):
            replay(1, 0, 1, 4, edit=4)
        with self.assertRaises(ValueError):
            install(8, 0)
