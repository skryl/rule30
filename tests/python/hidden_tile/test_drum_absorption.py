import unittest
from pathlib import Path

from research.hidden_tile.drum_decision.drum_absorption import code, synth
from research.hidden_tile.drum.hidden_tile_drum import MARK, cold, strip
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class AbsorptionTest(unittest.TestCase):
    def test_rebuild(self):
        lean = Path(__file__).resolve().parents[3] / "Rule30/HiddenTileDrumCover.lean"
        self.assertEqual(code(*synth(12, 9)), lean.read_text())

    def test_reports(self):
        for j, suffix, t, u in ((28, "11111", 22, 182), (27, "0", 62, 253),
                                (23, "1", 17, 182)):
            start = j + 9
            x = Row(suffix, start, strip(0, start - 13, 13)[::-1])
            data = sample(x, [(r, -4, j + 5) for r in range(u + 1)])[1]
            self.assertEqual(next(r for r, s in enumerate(data)
                                  if not cold(r, j - 1) and int(s[-1]) != cold(r, j)), t)
            self.assertEqual(next(r for r, s in enumerate(data)
                                  if int(s[-2]) != cold(r, j - 1)), t + 1)
            self.assertEqual(next(r for r, s in enumerate(data) if s.startswith(MARK)), u)
            self.assertIn(u % 91, (0, 71))
            self.assertIn(u - t - 7 * j, range(-84, 23))
