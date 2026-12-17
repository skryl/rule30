from unittest import TestCase
from unittest.mock import patch

from research.double_relay_bobbin_track.solo_pulse.double_relay_bobbin_track_solo_pulse import PROGRAM, replay, ring
from research.double_relay_bobbin_track.solo_drift.double_relay_bobbin_track_solo_drift import pack
from research.general.rule30.rule30 import Program


class PulseTests(TestCase):
    def test_true_halt_contrast(self):
        self.assertEqual(list(PROGRAM.states("01", 6)),
                         [(0, "01"), (1, "1"), (0, "10"), (1, "00"), (0, "0"), (1, "")])
        loop = list(PROGRAM.states("11", 6))
        self.assertEqual(loop[1:], [(1, "10"), (0, "010")]*3)
        with patch.object(Program, "states", side_effect=AssertionError):
            for w in ("01", "11"):
                s = replay(w)
                self.assertEqual(s.east, bytes(44)+b"\1")
                self.assertEqual(s.plain[0], 1)
                self.assertEqual(s.plain[-1], int(w == "01"))
                self.assertEqual(s.edited[-1], int(w == "11"))
                for k in (0, 1, 43, 44):
                    for column in (s.plain, s.edited):
                        self.assertEqual(ring(column[k:], s.east[k:]),
                                         44-k if column[-1] else None)

    def test_earlier_intervention(self):
        for w, emission, pos, release in (("01", 41_074_688, -495_140_908, 536_215_552),
                                          ("11", 324_157_440, -211_992_620, 536_150_016)):
            s = replay(w)
            self.assertEqual((s.emission, s.edit_site, s.release), (emission, pos, release))
            self.assertEqual(s.arrival, emission-pos)
            self.assertEqual(s.moving_bit, int(w[0]))
            self.assertLess(emission, release)
            self.assertEqual(s.plain[:-1], s.edited[:-1])
            self.assertNotEqual(s.plain[-1], s.edited[-1])

    def test_west_and_extra_distance(self):
        for extra in ("", "1", "001", "0"*60+"1"):
            a, b = replay("01", extra), replay("11", extra)
            drift = pack(extra) << 32
            self.assertEqual(a.western, -537_952_269-drift)
            self.assertEqual(a.western, b.western)
            self.assertEqual(a.common, b.common)
            self.assertEqual(a.common & 1, 1)
            self.assertEqual(a.arrival, 536_215_596+drift)
            self.assertEqual(a.arrival-b.arrival, 65_536)
            self.assertEqual((a.plain, b.plain), (replay("01").plain, replay("11").plain))

    def test_no_rearming_or_input_alias(self):
        self.assertIsNone(ring([0, 1], [1, 1]))
        self.assertEqual(ring([1, 1], [1, 1]), 0)
        with self.assertRaises(ValueError):
            replay("10")
        with self.assertRaises(ValueError):
            replay("01", "2")
