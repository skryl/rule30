import unittest
from itertools import product

from research.track.stamp import track_stamp as stamp


class StampTests(unittest.TestCase):
    def test_levels(self):
        for x in ("1", "0110", "11010001"):
            for k in range(len(x), len(x)+3):
                for bits in product("01", repeat=4):
                    v = "".join(bits)
                    for m in range(32):
                        d = stamp.date(x, k, v, m)
                        if k > len(x) or m % 2 == 0:
                            self.assertEqual(stamp.unpack(d), x)
                        if m % 4 == 0:
                            a, i, u = stamp.extract(d)
                            self.assertEqual((a, i, u[0]), (x, k, v[0]))
                    for retry in (0, 16 << 9, 112 << 9):
                        d = stamp.date(x, k, v, retry)
                        self.assertEqual(stamp.extract(d), (x, k, v))

    def test_alias(self):
        self.assertEqual(stamp.date("1", 1, "1", 13), stamp.date("10", 2, "1"))
        self.assertEqual(stamp.date("1", 1, "1", 14), stamp.date("1", 2, "1"))
        self.assertEqual(stamp.date("1", 1, "10", 4), stamp.date("1", 1, "11"))
        m, d = stamp.track_alias()
        self.assertEqual(m % 2, 1)
        self.assertEqual(stamp.unpack(d), stamp.encode("00100"))

    def test_all_strides(self):
        strides = set()
        for a, b, c in product("01", repeat=3):
            w = "0"+a+b+c+"0"
            k, _, f, t = stamp.synchronized(w)
            raw, j, _ = stamp.extract(t//(f << 101))
            self.assertEqual((raw, j), (stamp.encode(w), k))
            strides.add(f)
        self.assertEqual(len(strides), 8)

    @unittest.skipUnless(stamp.EXE.is_file(), "make orbit_fast")
    def test_direct(self):
        for backend in ("scalar", "auto"):
            a, b = stamp.replay(backend)
            self.assertEqual(a[3], [57, 473])
            self.assertEqual(b[3], [473])


if __name__ == "__main__":
    unittest.main()
