import os
import unittest
from itertools import product

from research.queue_veto.xnor.queue_veto_xnor import PINS, SLOT, START, digits, east, journey, replay, total


class XnorTests(unittest.TestCase):
    def test_lengths(self):
        self.assertEqual(total(0), 743002)
        for m in range(10):
            self.assertEqual(total(m) % 12, 10)
            self.assertLess(total(m), total(m+1))

    def test_source(self):
        for a, b in product((0, 1), repeat=2):
            states = list(journey(a, b))
            self.assertEqual(states[0], (0, digits(a, b)))
            self.assertEqual(len(states[3][1]), 92876 + 5*(a+b))
            self.assertEqual(len(states[-1][1]), 1 if a == b else 10)
            if a != b:
                self.assertEqual(states[12][1], "0001001" + "0"*182)

    def test_no_duplicate(self):
        base = east(0, 0)
        for a, b in product((0, 1), repeat=2):
            data = east(a, b)
            self.assertEqual(len(data), len(base))
            self.assertEqual(tuple(j for j, (x, y) in enumerate(zip(data, base)) if x != y),
                             tuple(j for j, high in zip(PINS, (a, b)) if high))

    def test_trajectory(self):
        for a, b in product((0, 1), repeat=2):
            raw = "01101" if a == b else "01011"
            self.assertEqual(replay(a, b)[1:3], (raw, 3 if a == b else 13))
            self.assertEqual(replay(a, b, diagnostic=True)[1:3], (raw, 13 if a == b else 3))

    @unittest.skipUnless(os.environ.get("XNOR_FULL"), "four complete Vane orbits")
    def test_alarms(self):
        for a, b in product((0, 1), repeat=2):
            self.assertEqual(replay(a, b, full=True)[3], (2*SLOT+START,) if a == b else ())


if __name__ == "__main__":
    unittest.main()
