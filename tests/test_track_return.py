import unittest
from itertools import product

from research.track.study_return import track_return as returned


class ReturnTests(unittest.TestCase):
    def test_widths(self):
        for h in range(6):
            w = list("1"*(5 << h))
            w[0] = w[4 << h] = "0"
            rank, depth, low, high = returned.interval("".join(w))
            self.assertEqual((rank, depth), ((600 << h)-59, (552 << h)-60))
            self.assertEqual(high-low, 8 << rank)
            w[2 << h] = "0"
            self.assertEqual(returned.interval("".join(w)), (rank, depth, low, high))
            self.assertEqual(returned.interval("".join(w), 5)[2], low+(5 << (rank+1)))
        for w in ("", "10000", "00001", "000000"):
            with self.assertRaises(ValueError):
                returned.interval(w)

    def test_all_waveforms(self):
        for r in range(4):
            mask = (1 << r)-1
            for cycle in product((0, 1), repeat=1 << r):
                def read(t):
                    return cycle[t & mask] ^ ((t >> r) & 1)
                for shift in range(r+1):
                    for odd in (1, 3, 7):
                        for b in (0, 1):
                            jump = odd << shift
                            s = returned.bisect(read, r, jump, b)
                            self.assertEqual((read(s), read(s+jump)), (b, 1-b))
        for args in ((0, 0), (1, 1), (1, 4)):
            with self.assertRaises(ValueError):
                returned.bisect(lambda _: 0, *args)

    @unittest.skipUnless(returned.EXE.is_file(), "make orbit_fast")
    def test_physical(self):
        rows = list(returned.fixture(diagnostics=True))
        self.assertEqual([v[-1] for v in rows], [None, 386884, 396611, 396611, 396013, None])
        self.assertEqual([v[1:7] for v in rows],
                         [("01", "0", "1", 331, 2658, 115243)]*3 +
                         [("11", "10", "0", 2505, 2658, 115243)]*3)


if __name__ == "__main__":
    unittest.main()
