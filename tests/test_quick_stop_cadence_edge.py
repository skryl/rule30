import unittest
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import tick
from research.quick_stop.cadence_edge.quick_stop_cadence_edge import BLOCKS, DRIVE, emit, graphs
from research.quick_stop.cadence_plane.quick_stop_cadence_plane import seed
from research.quick_stop.free.quick_stop_free import install
from research.quick_stop.free_wave.quick_stop_free_wave import MISS


class EdgeTests(unittest.TestCase):
    def test_regenerate(self):
        table = list(graphs())
        self.assertEqual((len(table), sum(g.depth for g in table)), (21, 493))
        self.assertEqual(len(table[0].labels), 202)
        self.assertEqual(len(table[-1].labels), 0)
        root = Path(__file__).resolve().parents[1]/"Rule30"
        for n in range(len(BLOCKS)):
            with redirect_stdout(StringIO()) as out:
                emit(table, n)
            self.assertIn(out.getvalue(), (root/f"QuickStopCadenceEdgeData{n}.lean").read_text())

    def test_low_followed_by_high(self):
        for z in MISS:
            if z & 1:
                continue
            for b in range(32):
                w = z | b << 7
                for t in range(11):
                    w = tick(w, DRIVE >> t & 1)
                self.assertEqual(w & 1, 1)

    def test_raw(self):
        windows = [(t, 1, 64) for t in range(1300)]
        for word, tail, edge in (("0100", "0", 20), ("1000", "0", 2),
                                 ("1010", "110", 2), ("1111", "10", 20)):
            row = install(seed(word), tail=tail)
            _, reference = sample(row, windows, "python")
            _, observed = sample(row, windows, "auto")
            self.assertEqual(reference, observed)
            for j in range(1, 64):
                period = all(observed[t][j-1:j+1] == observed[t+11][j-1:j+1]
                             for t in range(176, 1289))
                self.assertEqual(period, j < edge, (word, j))
            if edge == 20:
                samples = "".join(observed[t][20] for t in range(33, 1300, 11))
                self.assertNotIn("00", samples)
                self.assertNotIn("1"*91, samples)
