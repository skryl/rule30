from collections import Counter
from pathlib import Path
import unittest

from research.queue_dial.surge.queue_dial_surge import crossing, path, replay, visits


class Surge(unittest.TestCase):
    def test_certificate(self):
        source = Path(__file__).resolve().parents[1] / "Rule30/QueueDialSurgeTable.lean"
        text = source.read_text()
        chart, table = path(), visits()
        self.assertEqual(sum(len(w) for n, w in chart), 279)
        self.assertEqual(Counter(v[-1] for v in table), {0: 32, 1: 31, 2: 8, 3: 6, 4: 1})
        self.assertIn(",\n".join(f"  ⟨{n},{v}⟩" for n, v in chart), text)
        self.assertIn(",\n".join(f"  ⟨{t},{l},{d},{s}⟩" for t, l, d, s in table), text)

    def test_formula(self):
        table = visits()
        for n in range(256):
            self.assertEqual(crossing(200+78*n, table), (134+52*n, -66-26*n, 0))

    def test_crossings(self):
        self.assertEqual(replay(0, 0, (0, 44, 77))[1:], (11061, 6, 4))
        self.assertEqual(replay(0, 1, (0, 44, 77))[1:], (None, 6, 6))
        self.assertEqual(replay(1, 0, (0, 44, 77))[1:], (None, 6, 6))
        self.assertEqual(replay(1, 1, (0, 44, 77))[1:], (17925, 6, 4))
