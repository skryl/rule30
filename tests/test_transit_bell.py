import unittest

from rule30 import Program
from transit_bell import Target, key, replay


class BellObservationTests(unittest.TestCase):
    def test_degenerate(self):
        p = Target(Program(("1", "", "", "")), 1)
        self.assertEqual(key(p, 2, ""), (0, 2))
        self.assertEqual(key(p, 2, "0"), key(p, 2, "01"))
        self.assertNotEqual(key(p, 2, "0"), key(p, 2, "00"))
        self.assertEqual(key(p, 2, "01"), key(p, 9999, "01011"))

    def test_rectangles(self):
        self.assertEqual(replay()[1], (5, 16))
