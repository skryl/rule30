import unittest
from itertools import product

from research.compass_queue.flare_drift_cross_last.compass_queue_flare_drift_cross_last import install, read, replay, source
from research.general.orbits.orbits import EXE


class LastTest(unittest.TestCase):
    def test_shape(self):
        for n in range(8):
            for a, b in product("01", repeat=2):
                w = source(n, a+b)
                x = install(w)
                self.assertEqual(len(w), 12+4*n)
                self.assertEqual((w[1], w[-6]), (a, b))
                self.assertEqual(x.start, 24+286*(39+10*n))
                self.assertEqual((len(x.left), len(x.right)), (143, 143))
                for i in (0, 1):
                    ab = list(a+b)
                    ab[i] = str(1-int(ab[i]))
                    y = install(source(n, "".join(ab)))
                    self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
                    self.assertEqual([j for j in range(3) if x.data[j] != y.data[j]], [i])

    def test_invalid(self):
        for bits in ("", "0", "11x", "100"):
            with self.assertRaises(ValueError):
                source(0, bits)
        for w in ("0"*8, "0"*13, "1"*11+"x"):
            with self.assertRaises(ValueError):
                install(w)
        with self.assertRaises(ValueError):
            source(-1, "00")

    def test_decode(self):
        self.assertEqual(read("01", 1), ("01", 5))
        self.assertEqual(read("10", 1), ("1", 6))
        self.assertEqual(read("00", 1), ("", 0))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_intervention(self):
        for n, a, b, flip in product(range(3), "01", "01", (False, True)):
            with self.subTest(n=n, a=a, b=b, flip=flip):
                v = replay(n, a+b, flip=flip)
                self.assertEqual(v.generated, "0"+"01"*int(a)+"0010"+"01"*(2*n)
                                 +"0"*int(b)+"01001001")
                k = 39+10*n
                t = 35+572*k
                live = (a == b) ^ flip
                self.assertEqual((v.before, v.after), (str(int(a == b)), str(int(live))))
                self.assertEqual((v.tick, v.empty, v.first),
                                 (t, None, None) if live else (t, k+1, t+15))
                if live:
                    self.assertEqual(v.tail[:4], ((t, "1"), (t+15, "01"),
                                                 (t+20, "1"), (t+26, "01")))
                else:
                    self.assertEqual(v.tail, ((t, "0"), (t+15, "")))


if __name__ == "__main__":
    unittest.main()
