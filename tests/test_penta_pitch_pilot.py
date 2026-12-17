"""The auxiliary pilot row is a pure Rule 30 run."""
import unittest

from research.penta.pitch_pilot.penta_pitch_pilot import ADMIT, SAMPLE, replay, seed
from research.general.rule30.rule30 import Row


class Pilot(unittest.TestCase):
    def test_shape(self):
        x = seed()
        self.assertEqual((x.start, len(x.left), len(x.data), x.right), (-38, 12238, 873, "0"))
        self.assertEqual(sum(x[-7+i] << i for i in range(13)), ADMIT)

    def check(self, count, through=None, row=None):
        s = replay(count, through, row)
        self.assertEqual(s.admitted, [(39*k, -18*k-1) for k in range(count)])
        self.assertEqual(s.sampled, [(39*k+8, -18*k-1) for k in range(count)])
        return s.raw

    def test_all_ticks(self):
        self.check(1)
        self.check(48)
        x = seed()
        self.check(36, row=Row(x.data, x.start, x.left, "1100"))

    def test_late_match(self):
        raw = self.check(12, 2400)
        self.assertIn((2370, -73, SAMPLE), raw)
        self.assertIn((164, -73, SAMPLE), raw)

    def test_flip(self):
        x = seed()
        n = -1-x.start
        z = x.data[:n]+str(1-int(x.data[n]))+x.data[n+1:]
        y = Row(z, x.start, x.left, x.right)
        self.assertEqual(replay(1, 0, y).raw, [])
        self.assertEqual(replay(1, 0).raw, [(0, -1, ADMIT)])

    def test_bad(self):
        with self.assertRaises(ValueError):
            replay(0)
        with self.assertRaises(ValueError):
            replay(1, -1)
