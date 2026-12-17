"""Raw recurrent sockets, arbitrary tails and repeated suffix changes."""
from ast import literal_eval
from pathlib import Path
import re
import unittest

from research.double_relay_bobbin_track.post_flash_wheel.double_relay_bobbin_track_post_flash_wheel import check, initial, paths
from research.double_relay_bobbin_track.post_flash_twin.double_relay_bobbin_track_post_flash_twin import launch


class TestWheel(unittest.TestCase):
    def test_guards(self):
        root = Path(__file__).resolve().parents[1]
        proof = (root / "Rule30/DoubleRelayBobbinTrackPostFlashWheel.lean").read_text()
        text = proof.split("(match k,q with")[1].split(").getD j")[0]
        tables = re.split(r"\| \.[a-d],(?:true|false) => ", text)[1:]
        self.assertEqual(len(tables), 8)
        for i, table in enumerate(tables):
            self.assertEqual(literal_eval(table.strip()), paths(i // 2, i % 2))

    def test_recurrence(self):
        for k in range(4):
            for b in (0, 1):
                for tail in ("0", "1", "100101101"):
                    row = initial(k, b, tail)
                    _, raw = check(row, 0, 0, k, b, 80)
                    _, changed = check(row, 0, 0, k, b, 80, times=[0, 7, 18, 30])
                    self.assertEqual(raw[1][:-1], changed[1][:-1])
                    self.assertNotEqual(raw[1][-1], changed[1][-1])
                    self.assertEqual(raw[31:], changed[31:])

    def test_twin_entry(self):
        for b in (0, 1):
            for east in ("0", "11010"):
                check(launch(b, east), 54, -7, 0, 1 - b, 80)
                check(launch(b, east), 54, -7, 0, 1 - b, 80, times=[3, 38])


if __name__ == "__main__":
    unittest.main()
