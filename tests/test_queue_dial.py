import unittest

from research.general.orbits.orbits import sample
from research.queue_dial.overview.queue_dial import GUARD, RAY, alarm, check, install, source, trace


class DialTest(unittest.TestCase):
    def test_one_pin(self):
        x, y = install("1"), install("10")
        self.assertEqual((x.left, x.right, x.start), (y.left, y.right, y.start))
        self.assertEqual([i for i in range(x.start, 1) if x[i] != y[i]], [RAY])
        self.assertEqual([x[i] for i in (-17, -16, -12, -11)], [0, 1, 1, 0])
        self.assertEqual(install("10", True), y)
        self.assertNotEqual(install("1", True), x)

    def test_launches(self):
        self.assertEqual(list(source("1")), [(0, 0, "1"), (17, 1, "10"), (19, 0, "0")])
        self.assertEqual(list(source("10")), [(0, 0, "10"), (33, 1, "010")])
        for w in ("", "0", "11", "101"):
            with self.assertRaises(ValueError):
                install(w)

    def test_vertical(self):
        for prep in (False, True):
            hit = trace("1", 17, prep)[1]
            self.assertEqual(hit, "0"*12+"111011")
            self.assertEqual(alarm(hit), 17)
            self.assertEqual(alarm(hit[:-1]), None)
            self.assertEqual(alarm(GUARD), 4)
            live = trace("10", 19, prep)[1]
            self.assertEqual(hit[-4:], live[-4:])
            self.assertIsNone(alarm(live))

    def test_change(self):
        # Cover the common left period, both light cones and the right tail.
        windows = [(17, -1100, 1120)]
        x, y = [sample(install(w, True), windows)[1][0] for w in ("1", "10")]
        self.assertEqual([i-1100 for i in range(len(x)) if x[i] != y[i]], [0])
        self.assertEqual(trace("1", 256, True, True), trace("10", 256))
        self.assertEqual(alarm(trace("1", 64, clear=True)[1]), 24)
        with self.assertRaises(ValueError):
            trace("10", 64, clear=True)

    def test_reference(self):
        self.assertEqual(check(256, "python"), "python")
        check(1024)
