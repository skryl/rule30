import unittest

from research.compass_queue.flare.compass_queue_flare import bit
from research.copper_guard.lattice.copper_guard_lattice import lifts, phase_miss, wall
from research.coupler.dual.coupler_dual import TARGET


class LatticeTests(unittest.TestCase):
    def test_western_phases(self):
        for p in range(1, 144):
            j = phase_miss(p)
            self.assertNotEqual(int(bit(2-p+39*j)), TARGET[j] == "0")
            self.assertEqual(phase_miss(p + 143), j)

    def test_square(self):
        self.assertTrue(lifts("2", [[0]], [[0]]))
        self.assertFalse(wall("2", [[0]]))
        self.assertFalse(lifts("1", [[0]], [[0]]))
        self.assertFalse(lifts("2", [[]], [[0]]))

    def test_clock(self):
        code = TARGET*2
        m = len(code)
        edges = [[(i + 1) % m] for i in range(m)]
        self.assertTrue(wall(code, edges))
        self.assertFalse(lifts(code, [[i] for i in range(m)], edges))
        edges[-1] = []
        self.assertFalse(wall(code, edges))
