import unittest
from pathlib import Path

from research.hidden_tile.drum_decision.drum_retreat import code
from research.hidden_tile.drum.hidden_tile_drum import MARK, cold, strip
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class RetreatTest(unittest.TestCase):
    def test_rebuild(self):
        lean = Path(__file__).resolve().parents[3] / "Rule30/HiddenTileDrumRetreat.lean"
        self.assertEqual(code(), lean.read_text())

    def test_periodic_continuations(self):
        j = 25
        left = strip(0, j - 13, 13)[::-1]
        bit = str(cold(0, j))
        other = str(1 - cold(0, j))
        exact = strip(0, j + 1, 13)
        for prefix, tail in ((bit, exact), (other, exact), (bit, "0"), (bit, "110")):
            x = Row(prefix, j, left, tail)
            length = j + 1 + 13 * len(tail)
            decision = any(int(x[i]) != cold(0, i) for i in range(length))
            self.assertEqual(decision, (prefix, tail) != (bit, exact))
            samples = sample(x, [(t, -4, 5) for t in range(27 * length + 135)])[1]
            self.assertEqual(MARK in samples, decision)
