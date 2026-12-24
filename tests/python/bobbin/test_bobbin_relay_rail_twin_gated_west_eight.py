"""Physical checks for an eight-tick controller consuming arbitrary east bits."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_west_eight as west
from research.general.orbits.orbits import EXE


class WestEightTests(unittest.TestCase):
    def test_coordinates(self):
        x = west.row(5)
        self.assertEqual([x[i] for i in range(5)], [1, 0, 1, 0, 0])
        self.assertEqual("".join(str(x[-1-i]) for i in range(135)),
                         west.PROFILE+west.PERIOD)
        with self.assertRaises(ValueError):
            west.row(-2)
        with self.assertRaises(ValueError):
            west.replay(0, -1)

    def test_gate(self):
        self.assertEqual(sum(map(west.gate, range(64))), 23)
        for pin in range(6):
            self.assertTrue(any(west.gate(x) != west.gate(x ^ (1 << pin))
                                for x in range(64)))
        for w in range(256):
            end = list(west.row(w).cone(-8, -1, 8))[-1]
            self.assertEqual(end, tuple(map(int, west.PROFILE[:7][::-1]))+(west.gate(w),))

    def test_ranks(self):
        a, b = west.ranks(6, west.uses), west.ranks(9, west.sets)
        self.assertEqual((max(a), max(b)), (5, 11))
        for w in range(65536):
            q = west.advance(w)
            self.assertTrue(west.uses(w) or a[q % 64] < a[w % 64])
            self.assertTrue(west.sets(w) or b[q % 512] < b[w % 512])

    def test_whole(self):
        for w in (0, 1, 55, 32310, 2**32+1):
            west.replay(w, 9, "python", full=True)
            if w:
                self.assertEqual(west.advance(w).bit_length(), w.bit_length()+9)

    def test_feedback(self):
        _, x = west.replay(0, 8, "python")
        _, y = west.replay(64, 8, "python")
        self.assertEqual(west.compare(6, x, y), (2, 2))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_distance(self):
        _, x = west.replay(0, 706)
        _, y = west.replay(2**1024, 706)
        self.assertEqual(west.compare(1024, x, y), (704, 705))
        self.assertEqual((x[705] & 63, y[705] & 63), (32, 33))


if __name__ == "__main__":
    unittest.main()
