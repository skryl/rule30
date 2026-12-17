import unittest
from itertools import product
from pathlib import Path

from research.double_relay_bobbin_track.heddle.double_relay_bobbin_track_heddle import install
from research.double_relay_bobbin_track.heddle_unique.double_relay_bobbin_track_heddle_unique import actual_taps, edge, packed, survey, witness


class UniqueTests(unittest.TestCase):
    def test_raw_station(self):
        for east in ("", "101010", "1111111", "00011011"):
            x = install(east)
            for t, row in enumerate(x.cone(-146, 1, 150)):
                if t % 11 == 2:
                    self.assertNotEqual(row[0], row[-5])
                self.assertEqual(row[-5:] == (1, 0, 0, 0, 1), t % 11 == 0)
                for j in range(-8, 0):
                    self.assertEqual(row[j+146], edge(t, j))
                if t:
                    j = witness(t)
                    self.assertNotEqual(row[j+146], x[j-t])

    def test_table(self):
        file = (Path(__file__).resolve().parents[1] / "Rule30" /
                "DoubleRelayBobbinTrackHeddleUniqueWave.lean")
        self.assertIn(hex(packed()), file.read_text())
        self.assertEqual([d for d in range(1, 144) if witness(d) == -8], [94])
        self.assertEqual(witness(94+143), -8)
        with self.assertRaises(ValueError):
            witness(0)

    def test_scalar_taps(self):
        for east, p in product(("", "1", "10101"), (1, 2, 3, 5)):
            x = install(east)
            taps = actual_taps(x, 5, p)
            for r, j in enumerate(taps):
                d = p << r
                lo, hi = -8, d+5+len(east)
                values = list(x.cone(lo, hi, d))[-1]
                changes = [k-d for k in range(lo, hi+1) if values[k-lo] != x[k-d]]
                self.assertEqual(max(changes), j)

    def test_launch_envelope(self):
        self.assertEqual([(e.tick, e.head) for e in survey("0", 4)],
                         [(5, 3), (40, 34), (320, 306), (2560, 2539)])
        for w in ("0", "1", "00", "11", "01", "10"):
            entries = survey(w, 2, "01100101", 3)
            self.assertGreater(entries[1].head, entries[0].head)

    def test_appointment_spacing(self):
        for k in range(4):
            d = 16 << (3*k)
            self.assertLess(8*d+34+8, 11*d)
            for m in range(1, 11):
                self.assertNotEqual((d*m) % 11, 0)


if __name__ == "__main__":
    unittest.main()
