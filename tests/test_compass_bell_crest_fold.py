"""Regeneration, physical report times and one-cell cancellation."""
import unittest
from itertools import product

from research.compass_bell.crest_fold import compass_bell_crest_fold as f
from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.general.orbits.orbits import EXE


class FoldTest(unittest.TestCase):
    def test_registers(self):
        for m, n, u, v in product(range(5), repeat=4):
            xs = [(m, n), (u, v)]
            w = f.seed(xs)
            self.assertEqual(f.parse(w), xs)
            q = list(f.script(w))
            k = next((i for i, (a, b) in enumerate(q) if a != b), None)
            j = f.source(w, 4*len(q)+1)
            self.assertEqual(k is None, m == n and u == v)
            self.assertEqual(j, None if k is None else 4*k+1)

    def test_power(self):
        for d in range(9):
            w = f.seed([(1 << d, 0)])
            q = list(f.script(w))
            marks = [i for i, (a, b) in enumerate(q) if a != b]
            self.assertEqual(len(marks), 1)
            self.assertGreaterEqual(marks[0], 1 << d)
            self.assertEqual(f.source(w, 4*len(q)), 4*marks[0]+1)

    def test_unbounded(self):
        for xs in ([], [(0, 0)], [(2, 2), (7, 7)]):
            w = f.seed(xs)
            self.assertIsNone(f.source(w, 32768))
            self.assertGreater(list(f.heads(w, 32768))[-1][1], 1024)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "needs exact orbit tools")
    def test_physical(self):
        self.assertEqual(f.replay([(0, 1)]).first, 63713)
        self.assertEqual(f.replay([(1, 0)]).first, 65089)
        self.assertEqual(f.diagnostic([(1, 0)])[:2], (65073, None))
        self.assertEqual(f.diagnostic([(1, 0), (1, 0)])[:2], (65073, 229365))
