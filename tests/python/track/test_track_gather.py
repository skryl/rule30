import unittest
from itertools import product

from research.track.gather import track_gather as gather


class GatherTests(unittest.TestCase):
    def test_waveforms(self):
        for depth in range(1, 5):
            half = 1 << depth
            for tail in product((0, 1), repeat=half-1):
                cycle = (0,)+tail

                def read(i):
                    return cycle[i % half] ^ ((i >> depth) & 1)

                k = gather.triple(read, depth)
                self.assertEqual([read(k+j) for j in range(3)], [0, 0, 1])
        for d in (0, 1):
            with self.assertRaises(ValueError):
                gather.triple(lambda _: 0, d)

    def test_dates(self):
        for h in range(2):
            expected = gather.schedule("0"*(5 << h))
            for w in product("01", repeat=5 << h):
                if w[0] == w[4 << h] == "0":
                    self.assertEqual(gather.schedule("".join(w)), expected)
        for h in range(2, 7):
            w = "0"*(5 << h)
            r, p, t = gather.schedule(w)
            self.assertEqual(gather.schedule(w, 3)[2], t+3*(p << (r+1)))

    @unittest.skipUnless(gather.EXE.is_file(), "make orbit_fast")
    def test_orbits(self):
        data = list(gather.fixture())
        self.assertEqual([row[-1] for row in data], [536899, None]*2)
        self.assertEqual([row[4:6] for row in data],
                         [(129, 524), (129, 3466), (1, 396), (1, 3338)])
        self.assertEqual({row[6:8] for row in data}, {(3586, 155979)})


if __name__ == "__main__":
    unittest.main()
