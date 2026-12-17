import unittest
from itertools import product

from research.compass_queue.flare_drift_cross.compass_queue_flare_drift_cross import install, replay, source, stamp, uniform
from research.general.orbits.orbits import EXE


class CrossTest(unittest.TestCase):
    def test_invalid(self):
        for bits in ("", "0", "xxx", "100"):
            with self.assertRaises(ValueError):
                source(0, 1, 2, bits)
        with self.assertRaises(ValueError):
            install(0, 0, 0, "00")
        with self.assertRaises(ValueError):
            uniform("01")

    def test_layout(self):
        for n in range(8):
            for a, b in product("01", repeat=2):
                w = source(n, n, n, a+b)
                self.assertEqual(len(w), 8*n+6)
                self.assertEqual((w[2*n+1], w[6*n+3]), (a, b))
                x = uniform(w)
                self.assertEqual(x, install(n, n, n, w))
                self.assertEqual(x.start, 24+286*(26*n+16))
                self.assertEqual(x.data, str(1-int(a))+str(1-int(b))+"1")
                self.assertEqual((len(x.left), len(x.right)), (143, 143))

    def test_minimum(self):
        v = replay(0, 0, 0, "01", "python")
        self.assertEqual((v.empty, v.first, v.reversed), (16, 9202, None))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_independent(self):
        for r, s, t in product(range(2), repeat=3):
            for a, b in product("01", repeat=2):
                v = replay(r, s, t, a+b)
                k = 9*r+10*s+7*t+16
                self.assertEqual(v.contact, (15, 20+286*k, int(a == b)))
                self.assertEqual(v.empty, None if a == b else k)
                self.assertEqual((v.first, v.reversed),
                                 (None, stamp(k)) if a == b else (stamp(k), None))


if __name__ == "__main__":
    unittest.main()
