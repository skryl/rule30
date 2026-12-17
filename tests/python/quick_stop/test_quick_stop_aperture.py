import unittest
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path

from research.general.orbits.orbits import sample
from research.quick_stop.aperture.quick_stop_aperture import (
    BLOCKS, OUT, classify, colors, graphs, histories, tables,
)
from research.quick_stop.chord.quick_stop_chord import board
from research.quick_stop.free.quick_stop_free import install
from research.quick_stop.triplet.quick_stop_triplet import encode


class ApertureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.all_graphs = {g.width: g for g in graphs()}
        cls.g = cls.all_graphs[33]

    def test_ranks(self):
        self.assertEqual(sum(g.depth for g in self.all_graphs.values()), 878)
        self.assertEqual(len(self.g.labels), 4879)
        for w in range(11, 33):
            g = self.all_graphs[w]
            h = self.all_graphs[w+1]
            n, d = len(h.labels), h.depth
            for (t, z), i in g.labels.items():
                for u in range(2):
                    a = h.codes[2*i+u]
                    self.assertLess(a, n+2*d)
                    if a < n:
                        self.assertEqual(h.labels[t, z+(u << w)], a)
                    j = g.edges[i][u]
                    if j == OUT:
                        continue
                    for v in range(2):
                        bit = (z >> (w-1)) ^ (u | v)
                        b = h.codes[2*j+bit]
                        if n <= b < n+d:
                            self.assertTrue(n <= a < b)
                        if a >= n+d:
                            self.assertTrue(n+d <= b < a)
                        if a < n and b < n:
                            self.assertEqual(h.edges[a][v], b)

    def test_histories(self):
        words, _, _, adj = classify(self.g)
        levels, _, arcs = histories(adj)
        self.assertEqual(list(map(len, levels)), [1, 11, 13, 18, 25, 40, 64, 111])
        self.assertLess(len(levels[-1]), 2**7)
        self.assertTrue(all((words[a] | words[b]) & (1 << 22) for a, b in arcs))
        self.assertFalse(any((z >> (4*i)) % 4096 == 0x990
                             for z in levels[7] for i in range(5)))

    def test_regenerate(self):
        root = Path(__file__).resolve().parents[3]/"Rule30"
        for n in range(len(BLOCKS)):
            with redirect_stdout(StringIO()) as out:
                tables(self.all_graphs, n)
            self.assertIn(out.getvalue(), (root/f"QuickStopApertureData{n}.lean").read_text())
        with redirect_stdout(StringIO()) as out:
            colors(self.g)
        self.assertIn(out.getvalue(), (root/"QuickStopApertureLabels.lean").read_text())

    def test_raw(self):
        words, _, _, adj = classify(self.g)
        levels, _, _ = histories(adj)
        windows = [(t, 1, 23) for t in range(166*11)]
        for row in (encode("01"), install(board(67).initial(66))):
            _, reference = sample(row, windows, "python")
            _, observed = sample(row, windows, "auto")
            self.assertEqual(reference, observed)
            self.assertNotIn("11101", "".join(b[2] for b in observed))
            packed = 0
            for j in range(80, 87):
                visible = int(observed[11*j][::-1], 2)
                packed = 16*packed+words.index(visible)
            self.assertIn(packed, levels[7])
