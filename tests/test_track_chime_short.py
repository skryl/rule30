import unittest

from research.flare.first.flare_first import bit
from research.general.orbits.orbits import EXE
from research.track_chime.short.track_chime_short import ALLOWED, board, loss, replay


class ShortClockTest(unittest.TestCase):
    def test_phases_and_first_loss(self):
        words = set()
        for i in range(11):
            trace = [str(bit(17+39*(i+j))) for j in range(25)]
            words.add(int("".join(trace[:6])[::-1], 2))
            self.assertEqual(loss(trace), len(trace))
            for j in range(5, 25):
                altered = trace.copy()
                altered[j] = str(1-int(trace[j]))
                self.assertEqual(loss(altered), j)
        self.assertEqual(sum(1 << w for w in words), ALLOWED)

    def test_guard(self):
        for b in (0, 1):
            row, tape = board(b)
            self.assertEqual(row.data, "0000110110"+tape)
            self.assertEqual(row.left, "".join(str(bit(17-i)) for i in range(143)))

    @unittest.skipUnless(EXE.is_file(), "run make orbit_fast for native replay")
    def test_generated_bit(self):
        for x, heads, a, b in ((0, "10000000001", (32, 34), (35, 32)),
                                (1, "01000000000", (32, 28), (28, 31))):
            readings, diagnostic = replay(x)
            self.assertEqual("".join(str(int(r.high)) for r in readings), heads)
            self.assertEqual((readings[-1].first, readings[-1].second), a)
            self.assertEqual((diagnostic.first, diagnostic.second), b)
