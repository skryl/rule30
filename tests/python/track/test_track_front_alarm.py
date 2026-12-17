from pathlib import Path
import unittest

from research.track.front.track_front import potentials, transitions
from research.track.front_alarm.track_front_alarm import ranks, word, pulse


class FrontAlarm(unittest.TestCase):
    def test_ranks(self):
        table = ranks()
        costs = potentials()
        graph, jumps = transitions()
        self.assertEqual((len(table), max(table.values())), (599, 39))
        lean = Path(__file__).resolve().parents[3]/"Rule30"/"TrackFrontRank.lean"
        self.assertIn(hex(word(table)), lean.read_text())
        for u, k in table.items():
            self.assertLessEqual(costs[u]+k, 58)
            if not k:
                self.assertEqual((u//8, costs[u]), (66, 30))
                continue
            self.assertNotIn(u, jumps)
            for v, d in graph[u]:
                self.assertLess(table[v], k)
                self.assertEqual(costs[v]-costs[u], 2*d+1)

    def test_first_010(self):
        for u, score in enumerate(potentials()):
            if score < 16:
                continue
            distance = 15+(u//8-16) % 13
            _, t = pulse(u//8, u % 8, distance, f"{u:011b}")
            self.assertEqual(t, 2*distance+30-score)

    def test_invalid(self):
        for site in (0, 12, 27):
            with self.assertRaises(ValueError):
                pulse(66, 0, site)
