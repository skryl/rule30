import re
import unittest
from pathlib import Path

from research.double_relay_bobbin_track.post_flash import double_relay_bobbin_track_post_flash as flash
from research.flare.first.flare_first import bit
from research.general.rule30.rule30 import Row


class Flash(unittest.TestCase):
    def test_certificate(self):
        sizes, table, west = flash.certificate()
        self.assertEqual(sizes, [192, 103, 75, 65, 60, 56, 52, 50, 48, 47, 45, 44])
        lean = Path(__file__).resolve().parents[1] / "Rule30/DoubleRelayBobbinTrackPostFlashRank.lean"
        tables = [int(v, 16) for v in re.findall(r"0x[0-9a-f]+", lean.read_text())]
        self.assertEqual(tables, [table, west])

    def test_heartbeat(self):
        for n in range(11):
            for t in range(11):
                w = sum(bit(33 - 13 * n + 39 * t + i) << i for i in range(9))
                self.assertFalse(flash.observed(w))
                if t == (17 + 26 * n) % 11:
                    self.assertEqual(w & 139, 137)
                    self.assertTrue(flash.observed(w ^ 128))

    def test_light_cones(self):
        for x in (Row("11001010001001", -7), Row("101", 6, "1011", "110001")):
            expected = [t for t, w in enumerate(x.cone(-5, 2, 86))
                        if flash.alarm(w[0], w[1], w[3], w[7])]
            self.assertEqual(flash.hits(x, 86), expected)

    def test_appointment(self):
        seen = set()
        for t in (0, 5, 11, 13):
            for depth in (1, 2, 3):
                raw, due, ordinary, changed = flash.replay(0x27A, t, depth, extra=280)
                seen.add(raw)
                self.assertEqual(bool(ordinary), raw ^ (depth % 2))
                self.assertNotEqual(bool(changed), bool(ordinary))
                seq = ordinary or changed
                self.assertEqual(seq[0], due)
                self.assertGreater(seq[-1], due + 100)
        self.assertEqual(seen, {0, 1})


if __name__ == "__main__":
    unittest.main()
