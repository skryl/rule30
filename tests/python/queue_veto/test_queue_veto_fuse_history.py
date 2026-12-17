import unittest
from pathlib import Path

from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.queue_veto.fuse_history.queue_veto_fuse_history import certificate, pack, transitions
from research.general.rule30.rule30 import Row


class HistoryTests(unittest.TestCase):
    def test_potentials(self):
        table = certificate()
        self.assertEqual(len(table), 143*8)
        self.assertEqual(sum(v < 14 for v in table), 457)
        self.assertEqual(set(table), set(range(18)))
        lean = Path(__file__).resolve().parents[3]/"Rule30"/"QueueVetoFuseTrackHistory.lean"
        self.assertIn(hex(pack(table)), lean.read_text())
        graph, long = transitions()
        for i, edges in enumerate(graph):
            if i in long:
                self.assertLess(table[i], 14)
            for j, d in edges:
                if table[i] >= 14:
                    self.assertGreaterEqual(table[j], 14)
                    self.assertLessEqual(table[i]+d, table[j])
                if table[j] < 14:
                    self.assertLess(table[i], 14)
                    self.assertLessEqual(table[i], table[j]+d)

    def test_uninterrupted_column(self):
        # The indicated sample includes the entire possible disturbance
        # in these short replays, by finite propagation speed.
        left = "".join(bit(14-i) for i in range(143))
        windows = [(t, 14-t, t+16) for t in range(90)]
        for tail in ("", "0"*26, "1"*30, "100110"*9, "11010"*13):
            x = Row(tail, 14, left)
            _, rows = sample(x, windows)
            lost = False
            for (t, start, length), cells in zip(windows, rows):
                b = next((start+i for i, cell in enumerate(cells)
                          if cell != bit(1+39*t+start+i)), start+length)
                if b <= 0:
                    lost = True
                if lost:
                    self.assertLess(b, 4)
