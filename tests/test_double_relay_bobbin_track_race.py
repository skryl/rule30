import unittest
from itertools import product

from research.double_relay_bobbin_track.race import double_relay_bobbin_track_race as race


class RaceTests(unittest.TestCase):
    def test_comparison(self):
        for u, v, suffix in product(range(10), range(10), ("", "10111", "111000")):
            t, strict = race.compare(u, v, suffix, "110")
            self.assertEqual(t, 4*v+6 if v <= u else None)
            self.assertEqual(strict, int(v < u) if v <= u else None)

    def test_gate(self):
        for m, a, b in product((1, 2, 5, 20, 120), (0, 1), (0, 1)):
            r = race.replay(m, a, b, "11100", "100")
            self.assertEqual(r.first, 2*m+2 if a and b else None)
            self.assertEqual(r.rails, (str(a)+str(b),)*m)

    def test_either_rail_can_veto(self):
        for i in range(20):
            for east in (0, 1):
                r = race.replay(20, 1, 1, "11111", "101", edits=[(i, east)])
                self.assertIsNone(r.first)

    def test_two_separated_edits(self):
        for i, j in ((0, 0), (0, 19), (3, 8), (4, 17), (19, 19)):
            u, v = (i, 0), (j, 1)
            for edits in [(), (u,), (v,), (u, v)]:
                r = race.replay(20, 0, 0, "11111", "110", edits=edits)
                self.assertEqual(r.first, 42 if len(edits) == 2 else None)
                self.assertEqual(r.rails[i], "00")

    def test_bounds(self):
        with self.assertRaises(ValueError):
            race.replay(0, 1, 1)
        with self.assertRaises(ValueError):
            race.replay(2, 1, 1, edits=[(2, 1)])


if __name__ == "__main__":
    unittest.main()
