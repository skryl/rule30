"""Direct ordinary Rule 30 replays, including an infinite live control."""
from unittest import TestCase

from research.double_relay_bobbin_track.retry_west.double_relay_bobbin_track_retry_west import flight
from research.general.rule30.rule30 import Program


class West(TestCase):
    def test_genuine_empty_and_quiet(self):
        # Same program. After the first low, 01 leaves a perpetual high.
        p = Program(("1",))
        for word, date, result, knocks in (("0", 48844, "01", (True, True)),
                                          ("00", 48838, "10", (True, False)),
                                          ("01", 48836, "10", (False, False))):
            f = flight(p, word, 1, 12, copy=5)
            self.assertLess(f.ready, f.veto[0])
            self.assertEqual((f.opening, f.release, f.left), (192, 48832, 48817))
            self.assertEqual((f.near_distance, f.far_distance), (17, 19))
            self.assertEqual(f.veto, (22208, 22187))
            self.assertEqual(f.timed(), word == "0")
            for arm in range(5):
                self.assertEqual(f.first(arm), (date, result))
                self.assertEqual(f.knocks(arm), knocks)
            self.assertEqual(f.diagonal == "1"*10+"0", word == "0")
        self.assertEqual(list(p.states("01", 101))[1:], [(0, "1")]*101)

    def test_later_cycles_too(self):
        for k in (5, 6, 19):
            for edit in (False, True):
                f = flight(Program(("1",)), "0", 1, 12, copy=k, change=edit, veto=5)
                self.assertEqual(f.veto, (22208, 22187))
                self.assertEqual(f.first(4)[1], "10" if edit else "01")
                self.assertEqual(f.knocks(4), (True, not edit))
                self.assertEqual(f.timed(), not edit)

    def test_dual_verdict(self):
        p = Program(("1",))
        for word, change in (("0", False), ("0", True), ("00", False), ("01", False)):
            f = flight(p, word, 1, 12, power=4, copy=5, change=change)
            for arm in (0, 1):
                if word == "0" and not change:
                    self.assertEqual(f.winners(arm), ("01", "01"))
                else:
                    self.assertIn("10", f.winners(arm))

    def test_real_eight_phase(self):
        # A genuine eight-phase command, with the same blank exteriors.
        f = flight(Program(("",)*8), "1", 1, 14, copy=2)
        self.assertEqual(f.opening, 4096)
        self.assertEqual(f.first(), (f.release+14, "01"))
        self.assertTrue(f.timed())
        self.assertEqual(f.knocks(), (True, True))

    def test_light_cone(self):
        for edit in (False, True):
            kw = dict(p=Program(("",)), word="", n=0, d=8, copy=2, change=edit)
            clipped = flight(**kw)
            self.assertEqual(clipped.first()[1], "10" if edit else "01")
            self.assertEqual(clipped, flight(**kw, full=True, backend="python"))

    def test_impossible_ranges(self):
        for d, k in ((3, 5), (15, 5), (12, 0)):
            with self.assertRaises(ValueError):
                flight(Program(("1",)), "0", 1, d, copy=k)
