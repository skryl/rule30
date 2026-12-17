import unittest

from research.moving_reel.sieve.moving_reel_sieve import PROGRAM, encode, replay
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import words


class SieveTest(unittest.TestCase):
    def test_short(self):
        for v in words(5):
            with self.subTest(v=v):
                replay(v, "python")

    def test_growth(self):
        for n in range(5):
            v = "00000100"*n+"0000010"
            a = replay(v, full=n == 0)
            self.assertEqual(a.selected[2::4], "110"*(n+1))
            if n == 0:
                self.assertEqual((a.output, a.halved, a.selected),
                                 ("00111110000", "00101010000", "00100010000"))

    def test_return_and_archive(self):
        v = "111100101010111"
        row = encode(v)
        raw = v[1::2]+v[::2]
        y = "".join(PROGRAM if b == "1" else "0" for b in raw)
        t = 143
        windows = [(t, 9, 1)]
        for b in raw:
            t += 99 if b == "1" else 11
            windows.append((t, 9, 1))
        self.assertEqual(sample(row, windows)[1], ["1"]*len(windows))
        windows = [(148+11*i, -17, 1) for i in range(len(y))]
        self.assertEqual("".join(sample(row, windows)[1]), y)

    def test_single_edits(self):
        v = "0000010"
        row, a = encode(v), replay(v)
        for i in range(len(a.output)):
            t = 148+11*i
            windows = [(t+2, -15, 1), (t+4, -13, 1)]
            flipped = [str(1-int(b[i])) for b in (a.halved, a.selected)]
            self.assertEqual(sample(row, windows, "python", flip=(t, -17))[1], flipped)
            self.assertEqual(sample(row, windows[1:], "python", flip=(t+2, -15))[1],
                             flipped[1:])
