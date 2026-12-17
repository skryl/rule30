from pathlib import Path
import unittest

from research.track_chime.gate.track_chime_gate import BYPASS, OPEN, LOW, HIGH, certificates, replay


class GateTests(unittest.TestCase):
    def test_routes(self):
        lean = (Path(__file__).resolve().parents[1] / "Rule30" /
                "TrackChimeGateCode.lean").read_text()
        paths = tuple(certificates())
        self.assertEqual(len(paths), 12)
        for i, v, _, path in paths:
            name = f"path{v}" if i == OPEN else f"lane{i}"
            self.assertIn(f"private def {name} := {hex(path)}\n", lean)

    def test_autonomous(self):
        self.assertEqual(replay(OPEN)[1:], ("01010", LOW))
        self.assertEqual(replay(OPEN, "001")[1:], ("01110", HIGH))
        for i, j in BYPASS.items():
            for east in ("", "001"):
                self.assertEqual(replay(i, east)[2], j)


if __name__ == "__main__":
    unittest.main()
