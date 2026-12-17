import unittest

from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Row
from research.transit.stride import transit_stride as stride


class StrideTests(unittest.TestCase):
    def test_observation_origin(self):
        t = stride.Test(0, 1, 2, "", "")
        _, readings = stride.movies(Row("1"), t, 0, 2, "python")
        self.assertEqual(readings[0], (0, ("10", "11")))
        self.assertEqual(readings[1], (0, ("10", "01")))
        with self.assertRaisesRegex(AssertionError, "movie sets differ"):
            stride.compare(t, Row("1"), Row("0"), 1, 0, "python")

    def test_queue(self):
        _, first, sizes = stride.replay(stride.QUEUE, depth=9)
        self.assertEqual(first, 256)
        self.assertEqual(sizes, (4, 4, 8, 16, 32, 64, 128, 256, 256, 256))

    @unittest.skipUnless(EXE.is_file(), "full Ring preparation uses orbit_fast")
    def test_ring(self):
        _, first, sizes = stride.replay(stride.RING)
        self.assertEqual(first, 2048)
        self.assertEqual(sizes, (4, 4, 8, 16, 32, 64, 128, 256, 512, 832, 1664, 3276, 3250))
