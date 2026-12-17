import unittest

from research.double_relay_bobbin_track.post_dovetail.double_relay_bobbin_track_post_dovetail import PROGRAM, miniature, tile
from research.double_relay_bobbin_track.post_scope.double_relay_bobbin_track_post_scope import (
    aligned, column, forecast, identify, lag, queue, restore,
)
from research.general.rule30.rule30 import Row, compile_trace, words


class PostScope(unittest.TestCase):
    def test_raw_cones(self):
        for west in words(5):
            for east in ("", "1", "01101"):
                x = Row(west+east, 1-len(west))
                observed = column(x, 0, len(west))
                if west:
                    raw = x.cone(0, 0, len(west)-1)
                    self.assertEqual(observed, "".join(str(v[0]) for v in raw))
                for k in range(len(west)+1):
                    strip, other = restore(observed, east, k)
                    self.assertEqual(strip, west)
                    self.assertEqual(other, column(x, -k, len(west)-k))

    def test_every_trace(self):
        for observed in words(8):
            strip, _ = restore(observed)
            self.assertEqual(strip, compile_trace(observed).data)
            self.assertEqual(column(Row(strip, 1-len(strip)), 0, len(strip)), observed)

    def test_first_change(self):
        for west in ("1111", "01001", "0"):
            for gap in range(16):
                for j in (0, 1, 7, 19):
                    start = -884-len(west)-gap
                    a = Row(west+"0"+"1"*gap+"001", start)
                    b = Row(west+"1"+"1"*gap+"001", start)
                    s = column(a, -884+j, gap+j+1)
                    t = column(b, -884+j, gap+j+1)
                    self.assertEqual(s[:-1], t[:-1])
                    self.assertNotEqual(s[-1], t[-1])

    def test_alignment(self):
        for payload in ("010", "001"):
            for w in ("0", "1", "111", "010", "1"*10, "000100101011", "01"*9):
                with self.subTest(payload=payload, w=w):
                    x = aligned(payload, w, "1111010110")
                    d = lag(payload, len(w))
                    s = column(x, 0, d+401)
                    self.assertEqual(s.index("1"), 164+len(w))
                    self.assertIsNone(identify(payload, s[:d+164]))
                    for r in (165, 401):
                        reading = identify(payload, s[:d+r])
                        self.assertEqual(reading.word, w)
                        self.assertEqual(reading.delay, d)
                        self.assertEqual(reading.receiver, column(x, -d, r))

    def test_physical_forecast(self):
        for w in ("01", "11"):
            row = tile(0, "010110101001101", w)
            reference = miniature(w)
            s = column(row, 164, 161)
            for cmd in reference:
                at = 164-cmd.tap
                for end in (at, at+1):
                    actual = tuple(forecast(s[:end], 4, PROGRAM, w, 4))
                    self.assertEqual(actual, reference[:cmd.rank+(end > at)])
                self.assertLess(at, cmd.tick)
            actual = tuple(forecast(s, 4, PROGRAM, w, 4))
            self.assertEqual(actual, reference)
            for cmd, (_, expected) in zip(actual, PROGRAM.states(w, 3)):
                self.assertEqual(queue(4, cmd), expected)
                self.assertEqual(cmd.raw, int(expected[0]))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            identify("001", "1")
        with self.assertRaises(ValueError):
            identify("001", "0"*164+"1"+"0"*2400)
        with self.assertRaises(ValueError):
            restore("01", offset=3)


if __name__ == "__main__":
    unittest.main()
