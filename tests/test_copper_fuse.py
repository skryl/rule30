from itertools import product
from unittest import TestCase

from research.copper.fuse.copper_fuse import calendar, replay, source


PAIRS = tuple(product((0, 1), repeat=2))


class TestCopperFuse(TestCase):
    def test_joint_calendar(self):
        for n in (0, 1, 3, 12, 75):
            strides, s = calendar(n)
            for d in strides:
                self.assertEqual(d % 256, 128)
            m = 18 + 7*n
            for a, b in PAIRS:
                x, marked, k, y, end, t = source(n, a, b)
                self.assertEqual((k, t), (92+14*n, s))
                self.assertEqual(x[5], str(1-b))
                self.assertEqual((x+"0")[k-m], str(a))
                self.assertEqual(y[:2], f"{a}{b}")
                self.assertEqual("0110" in y, not (a and b))
                self.assertEqual(marked, 63 if not b else None if a else 77+7*n)
                self.assertEqual(end, None if a and b else k+m+(2 if b else 184 if a else 65))

    def test_unmodified_and_forced_wire(self):
        for backend in ("python", "auto"):
            for a, b in PAIRS:
                self.assertEqual(replay(a, b, "", backend)[1:],
                                 (0, None) if a and b else (1, 74))
            self.assertEqual(replay(1, 1, "", backend, force=True)[1:], (0, 74))

    def test_all_reassignments(self):
        for tail in ("", "10110"*21, "1"*97):
            for original, target in product(PAIRS, repeat=2):
                self.assertEqual(replay(*original, tail, retarget=target)[1:],
                                 (0, None) if all(target) else (1, 74))

    def test_invalid(self):
        for x in ((-1, 0, 0), (1, 2, 0), (7, 1, -1)):
            with self.assertRaises(ValueError):
                source(*x)
        with self.assertRaises(ValueError):
            replay(0, 1, "", force=True)
        with self.assertRaises(ValueError):
            replay(1, 1, "", force=True, retarget=(0, 0))
