import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay_bobbin_track.post_bell.double_relay_bobbin_track_post_bell import CASES, HOP, ROUND, STATION, adjust, correction, first, replay
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.overview.tag_relay_apex_return import turn


class BellTests(unittest.TestCase):
    def test_adjust(self):
        for r in (0, 1, 913, 34567):
            gain = 64361*pow(2, r, 21295)
            for z in range(21295):
                q = adjust(r, z)
                self.assertLess(q, 21295)
                self.assertEqual((z+gain*q) % 21295, 0)
            t = 4*(1 << r)
            k = 82917
            delay = correction(r, t, k)
            self.assertEqual(delay % (4 << r), 0)
            self.assertEqual((t+delay+HOP*(k+delay)) % ROUND, 0)

    def test_labels(self):
        for b, start in enumerate((10, 4)):
            i = start
            for n in range(200):
                if n % 5 == 0:
                    self.assertGreater(WIDTHS[i], 15)
                    self.assertEqual((PHASES[i] >> 15) & 1, b)
                i = turn(4, i)

    def test_calendar(self):
        i, p, j = first()
        self.assertEqual(i, 40)
        self.assertEqual(p % ROUND, STATION)
        self.assertGreater(j, p+1000)
        self.assertEqual(j % 40, 1)
        with self.assertRaises(ValueError):
            correction(0, 7, 0)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_raw(self):
        for code in CASES:
            for edit in (None, 163, 165):
                q = replay(code, flip=edit)
                u = int(q.contact[2]) ^ (edit == 163)
                b = int(q.contact[4]) ^ (edit == 165)
                self.assertEqual(q.bits, str(u & b)*2)
                self.assertEqual(q.arrival, "0110"+str(u & b))


if __name__ == "__main__":
    unittest.main()
