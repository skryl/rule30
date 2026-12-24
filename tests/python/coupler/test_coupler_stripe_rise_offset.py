"""Regression tests for clock phase, marker order and the actual replies."""

import unittest

from research.coupler.stripe_select import coupler_stripe_rise_offset as offset
from research.general.rule30.rule30 import Row


class Offset(unittest.TestCase):
    def test_three_way_comparison(self):
        # At depth 18 the launch clocks 2 and 6 have the same rank
        # but they reach different positions after the first change.
        for edits, expected in [
            ((), [None, 15, 18, 15, 19, 15, 18, 15, 22]),
            ((17,), [17, 15, 17, 15, 17, 15, 17, 15, 17]),
            ((18,), [18, 15, 21, 15, 18, 15, 19, 15, 18]),
            ((18, 19), [18, 15, 19, 15, 18, 15, 21, 15, 18]),
        ]:
            values = offset.frames(offset.patch(*edits), 8, 32)
            self.assertEqual([offset.depth(x, 32) for x in values], expected)

    def test_coherence(self):
        # Copy just an eastern tail from clock 1. The next seven samples
        # must agree on this tail, independently of all added western data.
        reference = offset.frames(offset.BASE, 8, 48)
        word = f"{reference[1]:080b}"[::-1]
        for prefix in ("", "10101011"):
            row = Row(prefix+word, -48-len(prefix))
            self.assertEqual(offset.frames(row, 7, 48), reference[1:])
        self.assertIsNone(offset.depth(reference[4] >> (48-18), 18))

    @unittest.skipUnless(offset.EXE.is_file(), "build orbit_fast for the physical replay")
    def test_physical(self):
        _, groups = offset.verify(4)
        self.assertEqual([g.slot for g in groups["depth 18"]], [17, 23, 17, 19])
        self.assertEqual([g.new for g in groups["depth 17"]], [1, 1, 1, 0])
        self.assertEqual([g.marker for g in groups["advanced"]], [18, 15, 19])

    def test_reject(self):
        with self.assertRaises(ValueError):
            offset.patch(14)
        with self.assertRaises(ValueError):
            offset.frames(offset.BASE, -1, 32)
        with self.assertRaises(ValueError):
            offset.frames(Row("1", 32), 1, 20)
        with self.assertRaises(ValueError):
            offset.native(offset.BASE, 1, 18)
        with self.assertRaises(ValueError):
            offset.verify(3)
        with self.assertRaises(RuntimeError):
            offset.native(offset.BASE, backend="python")
