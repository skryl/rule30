"""Check all masks, exact orbits, sole source site and the live replacement."""
import unittest

from research.double_relay_bobbin_track.heddle.double_relay_bobbin_track_heddle import install, replay
from research.double_relay_bobbin_track.heddle_settle.double_relay_bobbin_track_heddle_settle import (
    ALARM, MEET, SITE, aperture, board, certify, use, verify,
)
from research.flare.first.flare_first import packed


class HeddleSettle(unittest.TestCase):
    def test_every_prefix(self):
        self.assertEqual(certify(), (32768, 4659, 3402, 2873, 2476, 2270, 2154, 2077, 2010))

    def test_round_seven_is_sharp(self):
        for tail in ("0", "1", "11010"):
            x = install(packed(0x10F683A >> 2, 78), tail)
            self.assertEqual(replay(x, 77).decoded[-2:], ((66, 1), (77, 0)))

    def test_distant_input(self):
        for tail in ("0", "1", "01101"):
            x, y = (board(b, "1001110", tail) for b in (0, 1))
            self.assertEqual([i for i in range(-200, 1212) if x[i] != y[i]], [SITE])
            self.assertEqual(verify(0, "1001110", tail)[0:2], (ALARM, ALARM+11))
            self.assertEqual(verify(1, "1001110", tail), ())
        x, y = (replay(board(b), ALARM).column for b in (0, 1))
        self.assertEqual(x[:853], y[:853])
        self.assertEqual((x[853], y[853]), ("0", "1"))

    def test_actual_site_8(self):
        for b in (0, 1):
            row = board(b)
            w = aperture(row)
            # Independent scalar whole-cone replay through the moment of use.
            c = None
            for c in row.cone(-9, 13, MEET):
                pass
            self.assertEqual(w, sum(bit << j for j, bit in enumerate(c)))
            self.assertEqual([use(w, u) for u in (0, 1)], [1, 0])
        with self.assertRaises(ValueError):
            use(0, 2)
        with self.assertRaises(ValueError):
            board(-1)
        with self.assertRaises(ValueError):
            verify(0, ticks=ALARM)


if __name__ == "__main__":
    unittest.main()
