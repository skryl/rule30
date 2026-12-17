import unittest

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, words
from research.track.west.track_west import hit, replay


class WestTests(unittest.TestCase):
    def test_tap_windows(self):
        for h in ("0", "1", "01"):
            self.assertEqual(replay(h)[1], 252)

    def test_all_local_patterns(self):
        for prefix in words(4):
            if len(prefix) != 4:
                continue
            for bit in "01":
                x = Row(prefix+bit+"00", -4)
                _, (a, b, c) = sample(x, [(0, -2, 2), (1, -1, 2), (2, 0, 1)])
                self.assertEqual(hit(a, b)+hit(b, c), int(bit))
                if bit == "1":
                    u = int(not hit(a, b))
                    _, (d,) = sample(x, [(u+1, u-1, 1)], flip=(u, u))
                    self.assertEqual(d, (a, b)[u][0])
