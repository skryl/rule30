import unittest
from itertools import product

from research.quick_stop.pair_feed.quick_stop_pair_feed import REPLACEMENTS, SETTLE, corrupt, observe, replay, seed, view


class PairFeedTests(unittest.TestCase):
    def test_independent_inputs(self):
        for bit in (0, 1):
            self.assertEqual(seed(0, bit) ^ seed(1, bit), 1 << 35)
            self.assertEqual(seed(bit, 0) ^ seed(bit, 1), 1 << 47)
        with self.assertRaises(ValueError):
            seed(0, 2)
        with self.assertRaises(ValueError):
            view("0"*50)

    def test_autonomous(self):
        for a, b in product(range(2), repeat=2):
            for backend in ("auto", "python"):
                r = replay(a, b, backend)
                self.assertEqual(r.saved, f"{a}{b}")
                self.assertEqual(r.writes, tuple(t for on, t in ((a, 22), (b, 66)) if on))
                self.assertEqual((r.empty, r.report), (110+44*(a+b), 142+44*(a+b)))
                self.assertEqual(r.tapes[2], f"0{b}0"+"01"*a)
                self.assertEqual(r.tapes[4], "0"+"01"*(a+b))
                self.assertEqual("".join(t[:1] for t in r.tapes[5:]), "01"*(a+b))

    def test_equal_lengths_distinct_histories(self):
        first, second = replay(1, 0), replay(0, 1)
        self.assertEqual(first.report, second.report)
        self.assertNotEqual(first.saved, second.saved)
        self.assertEqual(first.tapes[4:], second.tapes[4:])
        self.assertNotEqual(first.tapes[2], second.tapes[2])
        self.assertNotEqual(first.writes, second.writes)

    def test_raw_cells(self):
        _, rows = observe(1, 1, 176, "python")
        for t in (44, 88):
            self.assertEqual(rows[t][29]+rows[t][33], "01")
        self.assertEqual([view(rows[t]).head for t in (110, 132, 154, 176)], [0, 1, 0, 1])

    def test_all_replacements(self):
        for backend in ("auto", "python"):
            for (a, b, tick), beats in SETTLE.items():
                prefix = f"0{b}0" if tick == 44 else "0"+"01"*a
                for pair, k in zip(REPLACEMENTS, beats):
                    expected = prefix+pair, tick+11*k
                    self.assertEqual(corrupt(a, b, tick, pair, backend), expected)
        with self.assertRaises(ValueError):
            corrupt(0, 1, 44, "10")
        with self.assertRaises(ValueError):
            corrupt(1, 1, 88, "01")
        with self.assertRaises(ValueError):
            corrupt(1, 1, 88, "10", until=90)
