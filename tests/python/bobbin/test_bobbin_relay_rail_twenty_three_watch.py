from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_watch import (
    BASE, CLOCK, CODES, TILE, alarm, board, clip, cycle, decode, first,
    locations, windows,
)
from research.general.orbits.orbits import sample


class TestTwentyThreeWatch(TestCase):
    def test_clock(self):
        for width, word, after in ((299, BASE, BASE), (372, TILE[0], TILE[1]),
                                   (372, TILE[1], TILE[0])):
            values = list(cycle(word, width))
            carry = "".join(str(min(2, x >> (width-2))) for x in values[:-1])
            self.assertEqual(carry, CLOCK)
            self.assertEqual(values[-1], after)
        self.assertEqual(locations(), (9, [170, 204]))

    def test_decode(self):
        self.assertEqual(len(set(CODES)), 46)
        for word in range(512):
            self.assertEqual(alarm(word), word not in CODES)
        for index, value in enumerate(CODES):
            for difference in range(4):
                self.assertEqual(decode(value ^ difference), divmod(index, 23))

    def test_memory(self):
        row = board("011")
        for i in range(4):
            bit = int("0110"[i])
            _, views = windows(row, i, 93)
            self.assertEqual(views, [CODES[(23*bit+t) % 46] for t in range(94)])
            _, pins = sample(row, [(23*j, 23*j-372*i-5, 1) for j in range(5)])
            self.assertEqual(pins, [str(bit ^ (j % 2)) for j in range(5)])
        self.assertEqual(first(row, 1, 300)[1], None)

    def test_arrival(self):
        for i, t in enumerate((354, 685, 1006)):
            bit = int("010"[i])
            _, views = windows(clip(5, "010"), i, t)
            self.assertEqual(views[:-1], [CODES[(23*bit+j) % 46] for j in range(t)])
            self.assertTrue(alarm(views[-1]))
            self.assertEqual(decode(views[-1]), (bit ^ (t//23 % 2), t % 23))
        for bit, engine in product("01", ("python", "auto")):
            t = 145 if bit == "0" else 132
            self.assertEqual(first(clip(0, bit), 0, t, backend=engine)[1], t)

    def test_invalid(self):
        for f, args in ((board, ("20",)), (clip, (-1, "")), (decode, (512,)),
                        (alarm, (-1,)), (windows, (board(""), -1, 0))):
            with self.assertRaises(ValueError):
                f(*args)
