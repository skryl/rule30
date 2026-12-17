import itertools
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.drum.east_lamp_three.drum_east_lamp_three import install, replay, taps
from research.general.orbits.orbits import EXE


class ThreeBitLampTests(unittest.TestCase):
    def test_inputs(self):
        low = install(0, 0, 0, 1)
        high = install(1, 1, 1, 1)
        self.assertEqual([i for i in range(low.start, 698) if low[i] != high[i]], [1, 56, 78])
        self.assertEqual([high[i] for i in (1, 56, 78)], [1, 1, 1])

    def test_all_truth_tables_and_return(self):
        self.assertEqual(len(set(taps())), 256)
        self.assertTrue(all(0 <= t <= 11 and t <= x < 660-t for t, x in taps()))
        for a, b, c in itertools.product(range(2), repeat=3):
            # Replay checks all 256 raw cells in each slot and all 660
            # cells of each boundary, including the very last one.
            _, states, ports = replay(a, b, c, 2, right="10011")
            self.assertEqual(states, ((a, b, c), (a, b ^ a, c ^ (1-a)), (a, b, c)))
            self.assertEqual(ports[0], (1-a*b, max(b, c) if a else 1-c))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_independent_overrides(self):
        for a, b, c, v, w in itertools.product(range(2), repeat=5):
            with self.subTest(a=a, b=b, c=c, v=v, w=w):
                _, states, ports = replay(a, b, c, 3, writes=(f"{v}{w}",), right="01101")
                target = (a, v, c) if a else (a, b, w)
                self.assertEqual(ports[0][0], 1-a*b)
                self.assertEqual((states[1], states[3]), (target, target))

    def test_repeated_edits_and_reference(self):
        args = (0, 1, 0, 3)
        edits = ("00", "11", "10")
        raw = replay(*args, writes=edits)
        self.assertEqual(raw[1], ((0, 1, 0), (0, 1, 0), (0, 1, 1), (0, 1, 0)))
        self.assertEqual(raw[1:], replay(*args, "python", writes=edits)[1:])

    def test_invalid(self):
        for args in ((2, 0, 0, 2), (1, 0, 0, 0)):
            with self.assertRaises(ValueError):
                replay(*args)
        for edits in (("011",), ("10", "01"), ("12",)):
            with self.assertRaises(ValueError):
                replay(0, 0, 0, 1, writes=edits)
