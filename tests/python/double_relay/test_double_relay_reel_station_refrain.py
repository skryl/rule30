"""Exact compact Siren windows and the eight distinct single-cell controls."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.reel_station_refrain.double_relay_reel_station_refrain import EDITS, replay, source
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve


class Local(unittest.TestCase):
    def test_source(self):
        self.assertEqual(source(), ("0110", "110", "100110", "001100110", "01100110"))

    def test_two_missing_heads(self):
        for v, valid in ((10, {59}), (9, {51, 179})):
            self.assertEqual({evolve(771637 | (v << 26) | (w << 30), 15) & 255 for w in range(256)},
                             valid)

    def test_arguments(self):
        self.assertRaises(ValueError, replay, 1, 1)
        self.assertRaises(ValueError, replay, 0, edit="head1")
        self.assertRaises(ValueError, replay, 1, edit="unknown")


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(),
                     "build orbit_fast and preload_fast to replay the cone")
class Physical(unittest.TestCase):
    def test_missed(self):
        a = replay(right="01101")
        self.assertEqual(a.words, source())
        self.assertEqual(a.starts, (13138, 25366, 37594))
        b = replay(0, right="01101")
        self.assertEqual(b.fields[1], "01100")
        self.assertEqual(b.starts, ())
        self.assertEqual(replay(1, 5, busy=True).starts, (13138, 49822))

    def test_interventions(self):
        normal = replay()
        for edit, (t, _) in EDITS.items():
            with self.subTest(edit=edit):
                v = replay(edit=edit)
                self.assertEqual(v.starts, (910,) if edit == "open" else ())
                self.assertEqual(v.column[:t], normal.column[:t])
                if t == 12294:
                    self.assertEqual(v.words[:3], normal.words[:3])
                if t == 12213:
                    self.assertEqual(v.words[:2], normal.words[:2])


if __name__ == "__main__":
    unittest.main()
