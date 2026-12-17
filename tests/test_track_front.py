from pathlib import Path
import unittest

from research.track.front.track_front import flight, pack, potentials, transitions


class FrontTests(unittest.TestCase):
    def test_certificate(self):
        a = potentials()
        self.assertEqual(len(a), 1144)
        self.assertEqual(sum(k >= 16 for k in a), 599)
        lean = Path(__file__).resolve().parents[1]/"Rule30"/"TrackFront.lean"
        self.assertIn(hex(pack(a)), lean.read_text())
        graph, jumps = transitions()
        for u, edges in enumerate(graph):
            self.assertTrue(0 <= a[u] <= 13 or 16 <= a[u] <= 31)
            if u in jumps:
                self.assertLess(a[u], 16)
            for v, d in edges:
                if a[u] >= 16:
                    self.assertGreaterEqual(a[v], 16)
                    self.assertLessEqual(2*d+1, a[v]-a[u])
                elif a[v] < 16:
                    self.assertLessEqual(a[u]-a[v], d)

    def test_all_launches(self):
        for u, score in enumerate(potentials()):
            if score < 16:
                continue
            distance = 14+u % 19
            _, tick = flight(u//8, u % 8, distance, f"{u:011b}")
            self.assertIsNotNone(tick)
            self.assertTrue(2*distance-6 <= tick <= 2*distance+15)

    def test_bad_launch(self):
        with self.assertRaises(ValueError):
            flight(0, 0, 13)
