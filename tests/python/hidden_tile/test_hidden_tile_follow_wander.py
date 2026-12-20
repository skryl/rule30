"""Observe the generated bit at every tap and at a common stationary site."""

from itertools import product
import unittest

from research.general.orbits.orbits import EXE
from research.hidden_tile.follow.hidden_tile_follow_wander import install, replay, watch


class Wander(unittest.TestCase):
    def test_common_rail(self):
        x = install(0, 0, 0)
        self.assertEqual((x.start, len(x.left), x.right), (-2931, 210018, "0"))
        self.assertEqual(x.left, install(1, 1, 1).left)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_all_inputs(self):
        for a, b, c in product((0, 1), repeat=3):
            _, taps = replay(a, b, c, 8)
            d = int(not ((a or b) and c))
            self.assertEqual(taps, [(1909+n*(4647-34*d), -503-n*(1530+34*d), d)
                                    for n in range(8)])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_live_change(self):
        _, taps = replay(1, 1, 1, 8, flips=[3, 5])
        self.assertEqual(taps[3:7], [(15850, -5093, 0), (20463, -6657, 1),
                                    (25076, -8221, 1), (29723, -9751, 0)])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_fixed_station(self):
        for a, t in ((0, 209494), (1, 215671)):
            _, site, hit = watch(a, 0, 1, 1)
            self.assertEqual((site, hit), (-70883, (t, 1-a)))


if __name__ == "__main__":
    unittest.main()
