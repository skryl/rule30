"""Physical and synthetic checks for ties at the current record."""

import unittest

from research.coupler.stripe_select import coupler_stripe_rise_stop as stop
from research.coupler.stripe_select.coupler_stripe_rise_offset import EXE, patch


class Stop(unittest.TestCase):
    def test_equal_slot_is_not_equal_marker(self):
        # Both markers use data slot 17. The second marker sets a new
        # record within that slot. Its next exact return raises the alarm.
        flags = {1: ["11"]*8+["00"], 21: ["11"]*8+["01"],
                 41: ["11"]*8+["00"], 61: ["11"]*8+["01"]}
        events = stop.follow(flags, 9)
        self.assertEqual([(r.tick, r.marker, r.alarm) for r in events],
                         [(9, 15, False), (29, 16, False), (69, 16, True)])

    def test_overlapping_flags(self):
        flags = {7: ["11"]*12+["10"], 5: ["11"]*9+["01"],
                 9: ["11"]*12+["10"], 11: ["11"]*9+["01"]}
        events = stop.follow(flags, 13)
        self.assertEqual([(r.launch, r.marker, r.alarm) for r in events],
                         [(5, 18, False), (7, 23, False), (9, 23, True)])

    def test_delay(self):
        events = stop.predicted(patch(20), 16, 32)
        self.assertEqual([r.marker for r in events], [15, 18, 19, 20, 20])
        self.assertEqual([r.tick for r in events if r.alarm], [2097162])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for native checks")
    def test_contacts(self):
        for edits, expected in [((), []), ((15,), [393224]), ((17,), [524297])]:
            _, records = stop.replay(patch(*edits), count=4)
            self.assertEqual([r.tick for r in records if r.alarm], expected)

    def test_reject(self):
        with self.assertRaises(ValueError):
            stop.replay(patch(), 0)
        with self.assertRaises(ValueError):
            stop.follow({0: ["11"]}, 1)
        with self.assertRaises(ValueError):
            stop.follow({1: ["02"]}, 1)
        with self.assertRaises(ValueError):
            stop.follow({}, 0)
        with self.assertRaises(AssertionError):
            stop.follow({1: ["11"]*8}, 8)
