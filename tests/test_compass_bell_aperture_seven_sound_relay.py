import unittest
from itertools import product

from research.compass_bell_seven_sound.relay.compass_bell_aperture_seven_sound_relay import (
    geometry, install, launch, patch, replay, step, stream,
)
from research.compass_bell_seven_sound.census.compass_bell_aperture_seven_sound_census import release
from research.two_feedback.five.two_feedback_five import evaluate


class Relay(unittest.TestCase):
    def test_literal_truth_table(self):
        for n in range(1, 8):
            for bits in product("01", repeat=n):
                v = "".join(bits)
                self.assertEqual(len(stream(v)), 5*n-2)
                for b in range(2):
                    high = release(evaluate(stream(v), 3+b))
                    self.assertEqual(high, b and v.count("1") % 2)

    def test_source_and_physical_alarms(self):
        r = replay(1, "1")
        self.assertEqual(r, (1, "1", 1, 42431, 42529, 42529))
        for edit in (-2, -1, 0):
            self.assertIsNone(replay(1, "1", edit).phase_error)
        self.assertIsNone(replay(0, "1").pair)
        self.assertIsNone(replay(1, "0").pair)

    def test_whole_rows(self):
        v = "0110"
        for b in range(2):
            _, origin, rig = install(b, v)
            row = launch(b, v, 195)
            self.assertEqual(step(row) ^ step(row ^ (1 << (origin+rig.contact-1))),
                             1 << (origin+rig.contact))
            for i, (t, site) in enumerate(rig.letters):
                w = v[:i]+str(1-int(v[i]))+v[i+1:]
                self.assertEqual(launch(b, v, t) ^ launch(b, w, t), 1 << (origin+site))

    def test_reconstruction(self):
        self.assertEqual(patch(1, "1", "python"), patch(1, "1"))
        self.assertEqual(geometry(1).contact, 13462)
        with self.assertRaises(ValueError):
            install(0, "")
        with self.assertRaises(ValueError):
            stream("102")
