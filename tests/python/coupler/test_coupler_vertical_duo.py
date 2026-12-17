"""Recheck the stationary receiver on Duo contact cones.

These tests start at the contact date. The proof of the unchanged
prefix and transfer back to the true initialization is in Lean.
"""
import unittest
from itertools import product

from research.coupler.vertical.coupler_vertical import monitor
from research.general.orbits.orbits import sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.general.rule30.rule30 import Row


class TestTwoTapStationaryWord(unittest.TestCase):
    def test_all_contact_replacements(self):
        windows = [(t, -30, 1) for t in range(239)]
        for a, b in product(range(2), repeat=2):
            key = 0x018B50C7 | a << 30 | (1-b) << 28
            for extra in ("1", "0000", "1"+"011"*54, "0000"+"101"*54):
                row = Row(f"{key:031b}"[::-1]+extra, 1, wall(4))
                for u, v in product(range(2), repeat=2):
                    edits = [(0, x) for x, old, new in ((31, a, u), (29, b, v))
                             if old != new]
                    for backend in ("auto", "python"):
                        _, bits = sample(row, windows, backend, flips=edits)
                        self.assertEqual(monitor(bits), None if u and v else 206)
