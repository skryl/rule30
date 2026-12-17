import os
from pathlib import Path
import unittest

from research.hidden_tile.holly_apex_eye.hidden_tile_holly_apex_eye import certificates, replay, PERIOD


class EyeTests(unittest.TestCase):
    def test_paths(self):
        lean = (Path(__file__).resolve().parents[3] / "Rule30" /
                "HiddenTileHollyApexEyeCode.lean").read_text()
        paths = tuple(certificates())
        self.assertEqual(len(paths), 16)
        for v, path in paths:
            self.assertIn(f"private def path{v} := {hex(path)}\n", lean)

    @unittest.skipUnless(os.getenv("APEX_EYE_FULL"), "long exact light cones")
    def test_first_receipt(self):
        for delay, east in enumerate(("1000", "0000", "0111", "1001"), 1):
            _, _, starts = replay(5, east)
            self.assertEqual(starts, tuple(range(delay*PERIOD, 6*PERIOD, PERIOD)))

    @unittest.skipUnless(os.getenv("APEX_EYE_FULL"), "long exact light cones")
    def test_edits(self):
        _, obs, starts = replay(4, "0100", flips=[(0, 116)])
        self.assertEqual(obs[:2], ["001", "101"])
        self.assertEqual(starts, (2*PERIOD, 3*PERIOD, 4*PERIOD))
        _, obs, starts = replay(4, "0100", flips=[(1, 116), (2, 118)])
        self.assertEqual(obs[:3], ["101", "001", "100"])
        self.assertEqual(starts, (PERIOD, 2*PERIOD, 3*PERIOD, 4*PERIOD))


if __name__ == "__main__":
    unittest.main()
