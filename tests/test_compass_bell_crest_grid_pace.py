"""Literal source traces and independent 13-tick physical checks."""
import unittest

from research.compass_bell.crest_grid_pace import compass_bell_crest_grid_pace as p
from research.watch_head_canal.overview.watch_head_canal import WALL


class PaceTest(unittest.TestCase):
    def test_source(self):
        for h in range(1, 4):
            for m in range(2**h):
                j = 15+129*p.port(h, m)
                for n in range(2**h+1):
                    w = p.seed(h, m, n)
                    self.assertEqual(p.counts(w), (h, m, n))
                    marks = [i for i, (v, _) in enumerate(p.heads(w, j+1))
                             if i % 36 == p.MARK and v == "1"]
                    self.assertEqual(marks, [j] if m < n else [])

    def test_only_two_bits(self):
        for m, n in ((0, 1), (1, 0), (1, 1)):
            row = p.encode(p.seed(1, m, n))
            self.assertEqual((row.start, row.left, row.right), (1, WALL, WALL[::-1]))
            sites = [i+1 for i, x in enumerate(row.data) if x != row.right[i % 533]]
            self.assertEqual(sorted(sites), sorted((533*p.port(1, n)+55, 533*p.port(1, m)+61)))

    def test_gate(self):
        for n in (0, 1):
            r = p.replay(1, 0, n)
            self.assertEqual(r.test, 4659)
            self.assertEqual(r.alarm, 60578 if n else None)
            q = p.replay(1, 0, n, extra=0, edit=True)
            self.assertEqual(q.alarm, None if n else 60578)
