"""One binary channel, all rotations, arbitrary eastern data and live interventions."""
from itertools import product
import random
import unittest

from research.double_relay_bobbin_track.flare_echo_diode.double_relay_bobbin_track_flare_echo_diode import (
    CLOCK, QUIET, certify, detect, intercept, replay,
)
from research.flare.first.flare_first import bit
from research.general.rule30.rule30 import Row


class Diode(unittest.TestCase):
    def test_recovery_and_clock(self):
        self.assertEqual(certify(), (3, 0, 1, 3, 0, 0, 3, 0, 0, 3, 1))
        self.assertEqual(detect(CLOCK*5), ())
        self.assertEqual(len(QUIET), 11)
        for w in map("".join, product("01", repeat=6)):
            self.assertEqual(detect(w), () if w in QUIET else (5,))
        with self.assertRaises(ValueError):
            detect("00102")

    def test_unrestricted_upper_seed(self):
        rng = random.Random(1117625)
        left = "".join(str(bit(46-i)) for i in range(143))
        first = set()
        for n in range(4):
            for _ in range(4):
                field = "0001"+"".join(rng.choices("01", k=57))
                x = Row(field, 9+13*n, left, "01101")
                r = replay(x, 200, backend="python")
                stream = "".join(str(int(any(row))) for row in x.cone(-6, -5, 200))
                self.assertEqual(r.trace, stream)
                first.add(r.first)
        self.assertGreaterEqual(len(first), 4)
        x = Row("0001", 9, left, "0")
        self.assertEqual(replay(x, 40).first, None)
        self.assertEqual(replay(x, 41).first, 41)

    def test_generated_live_probe(self):
        for m in (1, 3):
            self.assertIsNone(intercept(m, False).first)
            r = intercept(m, True)
            self.assertEqual(r.first, 572*(4*m+1)+52)
            self.assertEqual(r.checked, 10)
            for j in range(2*m+1, 4*m+2):
                self.assertIsNone(intercept(m, True, edit=j).first)
        with self.assertRaises(ValueError):
            intercept(2, True, edit=4)

    def test_reel_and_bobbin(self):
        from research.compass_queue.flare_reel_full.compass_queue_flare_reel_full import install, due
        from research.flare.bobbin_two.flare_bobbin_two import install as board
        for length in range(3):
            for w in map("".join, product("01", repeat=length)):
                end = due(len(w))+13
                r = replay(install(w), end+130)
                self.assertEqual(r.first, end if length % 2 or "1" not in w[1::2] else None)
        self.assertIsNone(replay(board(0, "001000"), 1750).first)
        self.assertEqual(replay(board(0, "010000"), 1750).first, 1361)


if __name__ == "__main__":
    unittest.main()
