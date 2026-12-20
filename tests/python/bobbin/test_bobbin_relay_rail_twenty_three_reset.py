from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_reset import (
    BITS, WIDTH, arrivals, cut, patch, search,
)
from research.bobbin.relay.bobbin_relay_rail_twenty_three_watch import (
    CLOCK, board,
)
from research.general.orbits.orbits import sample


class TestTwentyThreeReset(TestCase):
    def test_converter(self):
        self.assertEqual(search(), (WIDTH, BITS))
        w = BITS
        for t, q in enumerate(CLOCK*2):
            self.assertEqual(w >> (WIDTH-2), 2-(t % 2))
            w ^= w << 1 | w << 2 | ((1 << int(q))-1)
            w &= (1 << WIDTH)-1
        self.assertEqual(w, BITS)

    def test_location_and_columns(self):
        for k in (0, 1, 8):
            a = cut(k)
            original = board("01")
            installed = patch(k, "01")
            self.assertEqual((installed.left, installed.right), (original.left, original.right))
            _, (word,) = sample(installed, [(0, a, WIDTH)])
            self.assertEqual(int(word, 2), BITS)
            for engine in ("auto", "python"):
                _, columns = sample(installed, [(t, t+a, 2) for t in range(150)], engine)
                self.assertEqual(columns, ["10", "01"]*75)
            single = patch(k, "01", 1)
            self.assertEqual([j for j in range(-744, a+WIDTH+299) if single[j] != original[j]], [a])

    def test_first_arrivals(self):
        for r, dates in ((WIDTH, (350, 661, 960, 1279, 1618, 1926)),
                         (1, (339, 661, 983, 1305, 1604, 1923))):
            _, events = arrivals(patch(0, "010", r), 6, 1950)
            for i, (t, word, bit, phase) in enumerate(events):
                self.assertEqual(t, dates[i])
                self.assertEqual(phase, t % 23)
                self.assertEqual(bit, int(i == 1) ^ ((t//23) % 2))
                self.assertEqual(len(word), 9)
                if i:
                    self.assertGreaterEqual(t, dates[i-1]+186)
        self.assertEqual(arrivals(patch(0, "010", 0), 3, 750)[1], [None]*3)

    def test_invalid(self):
        for args in ((-1, "0"), (1, "x"), (0, "0", WIDTH+1)):
            with self.assertRaises(ValueError):
                patch(*args)
        with self.assertRaises(ValueError):
            arrivals(board(""), 0, 10)
