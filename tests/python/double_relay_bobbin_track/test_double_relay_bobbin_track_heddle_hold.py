"""A bit coming from the east changes one stationary column forever."""
import random
import unittest

from research.double_relay_bobbin_track.heddle.double_relay_bobbin_track_heddle import install, replay
from research.double_relay_bobbin_track.heddle_hold.double_relay_bobbin_track_heddle_hold import (
    HIGH, LOW, certify, hold, ideal, occurrences, switch,
)
from research.flare.first.flare_first import packed


class Hold(unittest.TestCase):
    def test_certificates(self):
        self.assertEqual(certify(), ((313, 297), (113, 119)))

    def test_moving_input_stationary_signal(self):
        rng = random.Random(6859301582)
        for right in ("0", "1", "0111", "10010010"):
            east = "".join(rng.choices("01", k=169))
            low, high = [switch(b, east, right) for b in (0, 1)]
            self.assertEqual([i for i in range(-150, 251) if low[i] != high[i]], [34])
            for b, row in enumerate((low, high)):
                col = replay(row, 550).column
                self.assertEqual(col, ideal(b, 550))
                self.assertEqual(col[:201], "".join(str(w[0]) for w in row.cone(2, 2, 200)))
                self.assertEqual(col[66::11], str(b)*45)
                self.assertEqual(col[:61], ideal(0, 60))
                self.assertEqual(int(col[61]), 1-b)
                self.assertEqual(occurrences(col, "01000"), (57, 61) if b else ())
                self.assertEqual(occurrences(col, "01011"), tuple(range(65, 547, 11)) if b else ())
                self.assertEqual(occurrences(col, "0101"), tuple(range(65, 548, 11)) if b else ())
                self.assertEqual(len({col[t:t+3] for t in range(14)}), 8)
                for start in range(70):
                    self.assertEqual([start+t for t in occurrences(col[start:], "0101")],
                                     [t for t in range(65, 548, 11) if b and t >= start])

    def test_one_cell_edits_include_every_crossing(self):
        for right in ("0", "1", "1001"):
            lo, hi = [hold(b, "100010111", right) for b in (0, 1)]
            self.assertEqual([i for i in range(-150, 150) if lo[i] != hi[i]], [2])
            self.assertEqual(replay(lo, 439).column, LOW*40)
            self.assertEqual(replay(hi, 439).column, HIGH*40)
            for n in range(40):
                s = replay(lo, 439, edit=(n, 1)).column
                self.assertEqual(s, LOW*n + HIGH*(40-n))
                self.assertEqual(occurrences(s, "1011"), tuple(range(11*n, 440, 11)))

    def test_limits(self):
        # With arbitrary continuations even the entire next rows can coincide.
        a, b = install("1", "0"), install("0", "1")
        self.assertNotEqual(a[2], b[2])
        self.assertEqual(list(a.cone(-50, 50, 25))[1:], list(b.cone(-50, 50, 25))[1:])
        # For any prescribed 8 bits after site 2, this *common* continuation
        # clears the distinction from site 2 at all times after 132.
        for z in range(512):
            x = install(packed(z, 9) + "0"*126, "101011")
            self.assertEqual(replay(x, 241).column[132:], HIGH*10)

    def test_rejected(self):
        for f in (hold, switch):
            with self.assertRaises(ValueError):
                f(2)
        with self.assertRaises(ValueError):
            ideal(0, -1)
        with self.assertRaises(ValueError):
            occurrences("0", "")


if __name__ == "__main__":
    unittest.main()
