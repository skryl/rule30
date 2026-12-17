import os
import unittest

from research.track_chime.spindle.track_chime_spindle import (HEADER, START, base, digit, due, install, marker,
                                 outcome, reduced, replay, scale)


class SpindleTests(unittest.TestCase):
    def test_alignment(self):
        self.assertEqual((marker(0), due(0)+47), (377435, 1290947))
        for m in range(5):
            self.assertEqual(marker(m) % (137*19), 0)
            self.assertEqual(scale(m) % 12, 8)
            self.assertEqual(scale(m) % 137, 109)
            self.assertEqual((due(m)*25-95) % 137, 0)

    def test_single_difference(self):
        x, y = install(0), install(1)
        j = marker(0)+1-HEADER
        self.assertEqual(x.left, y.left)
        self.assertEqual((x.data[j], y.data[j]), ("0", "1"))
        self.assertEqual(x.data[:j]+x.data[j+1:], y.data[:j]+y.data[j+1:])
        self.assertEqual(x.data[:j-1], "".join(base(q) for q in range(HEADER, marker(0))))

    def test_selection(self):
        for m in range(4):
            for b in (0, 1):
                u = reduced(m, b)
                self.assertEqual(u, reduced(0, b))
                self.assertEqual(len(u), 55)
                self.assertEqual(u[46], str(b))
                self.assertEqual(outcome(m, b), not b)

    def test_packet(self):
        for m in range(3):
            for b in (0, 1):
                raw = "".join(digit(m, b, marker(m)-START+k) for k in range(32))
                self.assertEqual(int(raw[::-1], 2), 0xaa9c7f28+2*b)

    @unittest.skipUnless(os.environ.get("SPINDLE_FULL"), "set SPINDLE_FULL=1 for raw replay")
    def test_oscillator(self):
        for b in (0, 1):
            self.assertEqual(replay(b)[1], None if b else 1290947)


if __name__ == "__main__":
    unittest.main()
