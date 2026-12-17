from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.double_relay_bobbin_track.solo.double_relay_bobbin_track_solo import DARK, terminated
from research.double_relay_bobbin_track.solo_drift.double_relay_bobbin_track_solo_drift import Drift, fixture, monitor, pack
from research.general.rule30.rule30 import Program


class DriftTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.p = Program(("1",))
        cls.trial = fixture()

    def test_actual_moving_intervention(self):
        demo = self.trial
        self.assertEqual((demo.sent, demo.edit_site, demo.physical), (32769, -545, 0))
        self.assertEqual(demo.plain.index(1), 33281)
        self.assertEqual(demo.received, 33314)
        self.assertEqual(demo.received-demo.sent, -demo.edit_site)
        self.assertEqual(demo.plain[:33314], demo.edited[:33314])
        self.assertNotEqual(demo.plain[33314], demo.edited[33314])

    def test_late_starts(self):
        x = self.trial
        with patch.object(Program, "states", side_effect=AssertionError):
            for start in (0, 800, x.sent, x.sent+90, x.release):
                normal, cut = Drift(self.p, terminated), Drift(self.p, terminated)
                good = list(monitor(normal, x.plain[start:]))
                bad = list(monitor(cut, x.edited[start:]))
                self.assertEqual(good[:2], bad[:2])
                self.assertEqual([r.data.answer for r in good], [1]*4)
                self.assertEqual([r.data.answer for r in bad], [1, 1, 0])
                self.assertEqual([r.timing_bit for r in good], [1, 0, 0, 1])
                self.assertEqual(good[2].ticks, (27, 33))
                self.assertEqual(cut.solo.z, DARK)
                self.assertIsNone(cut.push(1, 1))
                self.assertEqual(normal.r, 513)
                self.assertEqual(normal.solo.z, 28665)

    def test_independent_bits_on_same_installation_family(self):
        for prefix in product("01", repeat=3):
            timing = "".join(prefix)+"1"
            raw = fixture("01", timing)
            r = Drift(self.p, terminated)
            visits = list(monitor(r, raw.plain))
            self.assertEqual(r.r, pack(timing))
            self.assertEqual([v.timing_bit for v in visits], list(map(int, timing)))
            self.assertEqual([v.data.answer for v in visits], [0, 1, 1, 1])
            self.assertEqual([v.data.after_input for v in visits], [False, False, True, True])

    def test_bad_settings(self):
        with self.assertRaises(ValueError):
            fixture("1", "0")
        with self.assertRaises(ValueError):
            fixture("01", n=1)
        with self.assertRaises(ValueError):
            Drift(self.p, terminated).push(0, "10")
