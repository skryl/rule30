"""Every tick of the fixed receiver, with independent inverse checks."""

import unittest

from research.quad.branch import quad_branch as branch
from research.quad.lamp import quad_lamp as lamp
from research.general.round_trip import round_trip
from research.general.orbits.orbits import EXE


class LampTests(unittest.TestCase):
    def test_controller(self):
        for m in (0, 1, 7, 8, 15, 27):
            data = lamp.controller(m, 57)
            self.assertEqual(len(data), 16*m+28+57)
            original = round_trip.controller(len(data), 0, m)
            self.assertEqual(int(data, 2), original & ((1 << len(data))-1))

    def test_reference(self):
        for q in (0, 1):
            run = lamp.replay((), q, backend='python')
            self.assertEqual(run['spatial'], [1768, 1785, 1802] if q else [])
            self.assertEqual(run['temporal'], [1769, 1786, 1803] if q else [])
        self.assertEqual(lamp.replay((), 1, 7)['temporal'], [])
        self.assertEqual(lamp.replay((), 1, 8)['temporal'], [1769])

    def test_labels(self):
        self.assertEqual(lamp.expected(branch.program('c:dec,inc'), 0), 1)
        self.assertEqual(lamp.expected(branch.program('c:s00'), 0), 0)
        self.assertEqual(lamp.expected(branch.program('c:s01,t00 10'), 0), 0)
        self.assertEqual(lamp.expected(branch.program('10 c:dec'), 0), 1)

    @unittest.skipUnless(EXE.is_file() and branch.PRELOAD.is_file(), 'native runners required')
    def test_comparison(self):
        run = lamp.replay(branch.program('c:inc,dec'), 0)
        self.assertEqual(run['spatial'], [658852, 658869, 658886])
        self.assertEqual(run['temporal'], [658853, 658870, 658887])

    @unittest.skipUnless(EXE.is_file() and branch.PRELOAD.is_file(), 'native runners required')
    def test_separator(self):
        same = branch.program('c:inc,dec')
        left = branch.program('c:t00,dec')
        right = branch.program('c:inc,t00')
        source, _, finish = lamp.layout(same)
        boundary = source-3518-5048+finish+14
        x, y, z = (lamp.cone(ops, 0, 0) for ops in (same, left, right))
        self.assertEqual(x[boundary:], z[boundary:])
        self.assertEqual(x[:boundary], y[:boundary])
        self.assertNotEqual(x, z)
        self.assertNotEqual(x, y)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            lamp.replay(branch.program('c:dec'), 0)
        with self.assertRaises(ValueError):
            lamp.cone((), 1, -1)
        with self.assertRaises(ValueError):
            lamp.cone((), 2)


if __name__ == '__main__':
    unittest.main()
