"""A given change can reach a scheduled head after the deadline for affecting 01."""

import unittest

from research.bobbin.reach.bobbin_reach import (
    BIRTH, HEAD, LOCK, PIN, PROBE, TRIGGER, initial, point, replay, reserve, walk,
)


class Reach(unittest.TestCase):
    def test_distinct_effects(self):
        ordinary = walk(initial(1, 1), TRIGGER)
        self.assertEqual(ordinary & 1, 1)
        self.assertEqual(walk(ordinary, HEAD - TRIGGER) & PROBE, 0)
        for t in (BIRTH, BIRTH + 1, TRIGGER, LOCK, HEAD):
            edit = replay(t)
            self.assertEqual(edit.contact, int(t != BIRTH))
            self.assertEqual(edit.head, 1)
            self.assertEqual(edit.site, point(t, PIN))

    def test_domain(self):
        for t in (BIRTH - 1, HEAD + 1):
            with self.assertRaises(ValueError):
                replay(t)

    def test_late_bounds(self):
        self.assertLess(reserve(1), 0)
        for i in range(2, 150):
            self.assertGreater(reserve(i), 0)
            if i >= 8:
                self.assertGreater(reserve(i, past_end=True), 0)


if __name__ == "__main__":
    unittest.main()
