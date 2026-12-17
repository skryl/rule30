import unittest

from research.flare.track_coincide.flare_track_coincide import ALL, certificate, install, pair, replay, seed, slot


class Coincidence(unittest.TestCase):
    def test_mask(self):
        self.assertEqual(certificate(), 1200)
        self.assertEqual(seed(0) ^ seed(1), 1 << 10)
        a, b = install(seed(0)), install(seed(1))
        self.assertEqual([i for i in range(200) if a[i] != b[i]], [130])
        self.assertEqual([slot(j) for j in range(10)], [0, None, 1, 2, 3, None, 4, 5, None, 6])
        with self.assertRaises(ValueError):
            seed(2)
        with self.assertRaises(ValueError):
            replay(0, 1)

    def test_all(self):
        for backend in ("auto", "python"):
            for shift in (0, 1):
                r = replay(ALL, 15, shift, backend=backend)
                self.assertEqual(r.codes, "250515634040067")
                self.assertEqual(set(r.codes), set("01234567"))
                self.assertEqual(r.first_00_end, 402+286*shift)
                self.assertEqual(r.spatial, 403+286*shift)

    def test_raw(self):
        for backend in ("auto", "python"):
            for shift in (0, 2):
                for payload in ("0", "1011", "00100"):
                    for b in (0, 1):
                        r = pair(b, shift, payload, backend=backend)
                        self.assertEqual(r.codes, "0404040067" if b else "0614040067")
                        self.assertEqual(r.first_00_end, 347+286*shift)
                        self.assertEqual(r.spatial, 348+286*shift)
