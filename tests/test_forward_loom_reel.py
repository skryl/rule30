import unittest
from itertools import product
from random import Random

from research.forward_loom.reel.forward_loom_reel import PERIOD, packed, replay


class TestReel(unittest.TestCase):
    def test_words(self):
        for length in range(4):
            for letters in product("01", repeat=length):
                bits = "".join(letters)
                log = replay(bits, (0, 1))
                self.assertEqual([t for t, j, a in log if a == "#"],
                                 [PERIOD*length, PERIOD*(length+1)])
                self.assertEqual("".join(a for _, j, a in log if j == 1),
                                 "."+bits+"#.")

    def test_raw(self):
        a, b = "110010100", "100110011"
        lo = -PERIOD*(len(a)+3)
        hi = 2*PERIOD
        self.assertEqual(packed(a, lo, hi) ^ packed(b, lo, hi),
                         sum(1 << (-lo-PERIOD*i)
                             for i in range(len(a)) if a[i] != b[i]))

    def test_free_lanes(self):
        rng = Random(30)
        bits = "1010100111000001"
        events = replay(bits, (0, 2, 5), lambda _: rng.getrandbits(1))
        self.assertEqual("".join(a for _, j, a in events if j == 5),
                         "."*5+bits+"#.")

    def test_diagnostic(self):
        bits = "101110"
        ports = (0, 1, 3)
        before = replay(bits, ports)
        for n in range(len(bits)):
            after = replay(bits, ports, flip=n)
            self.assertEqual([(t, j) for (t, j, a), (_, _, b) in zip(before, after)
                              if a != b], [((n+j)*PERIOD, j) for j in ports])

    def test_invalid(self):
        for bits in ("1012", "#"):
            with self.assertRaises(ValueError):
                replay(bits)
        with self.assertRaises(ValueError):
            replay("01", flip=2)
        with self.assertRaises(ValueError):
            replay("01", (-1,))


if __name__ == "__main__":
    unittest.main()
