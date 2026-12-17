"""Literal input pins, shared stock and the final release."""

from itertools import product
import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_serial.hidden_tile_holly_serial import WEST
from research.general.orbits.orbits import EXE, sample
from research.queue_veto.overview.queue_veto import pair
from research.general.rule30.rule30 import Row
from research.tag_relay.stock.tag_relay_stock import table
from research.tag_relay.veto.tag_relay_veto import seed
from research.tag_relay.veto_fixed.tag_relay_veto_fixed import (
    DELAY, _face, _observe, board, date, left, parse, replay,
)


class Tape(unittest.TestCase):
    def test_parse(self):
        for r, s, bits in product((0, 1, 7), (0, 2, 9), ("00", "01", "10", "11")):
            self.assertEqual(parse(seed(bits, r, s)), (r, s, bits))
        for m in (1, 13, 101, 512):
            low, high = pair(m)
            r, s, bits = parse(low)
            self.assertEqual(bits, "10")
            self.assertEqual(parse(high), (r, s, "01"))

    def test_bad_input(self):
        for w in ("", "0"*25, "x", seed("10")+"0", "1"+seed("01")[1:]):
            with self.assertRaises(ValueError):
                parse(w)
        with self.assertRaises(ValueError):
            board(seed("01"), -1)
        with self.assertRaises(ValueError):
            replay(seed("10"), flip=30)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "requires orbit_fast and preload_fast")
class Literal(unittest.TestCase):
    def test_raw(self):
        cards = (table((4,)*8),)
        fixed = _face(cards, "00", "auto", True)
        for bits in ("00", "01", "10", "11"):
            row = _face(cards, bits, "auto", True)
            self.assertEqual((row.start, len(row.data)), (left(1), 47-left(1)))
            self.assertEqual((row.left, row.right), (WEST, "0"))
            self.assertEqual((row[36], row[38]), tuple(map(int, bits)))
            self.assertEqual([row.start+j for j, (x, y) in enumerate(zip(row.data, fixed.data))
                              if x != y], [36+2*i for i, d in enumerate(bits) if d == "1"])
            i = int(bits+"1", 2)^4
            for east in ("0", "01011"):
                _, (cells,) = sample(Row(row.data, row.start, WEST, east), [(DELAY, 0, 11)])
                self.assertTrue(cells.startswith(packet(i)))
        z = _observe(fixed, 1)
        cone = _observe(_face(cards, "00", "auto", False), 1)
        self.assertEqual(z, cone)
        self.assertEqual((z.alarms, z.marks), ((date(1),), (date(1),)))

    @unittest.skipUnless(os.getenv("TAG_VETO_FIXED"), "set TAG_VETO_FIXED=1 for whole columns")
    def test_full(self):
        loud = replay(seed("01"), 3)
        forced = replay(seed("10"), 3, flip=29)
        cancelled = replay(seed("01"), 3, flip=32)
        self.assertEqual(loud.marks, tuple(date(k) for k in range(30, 34)))
        self.assertEqual(loud.alarms, (date(33),))
        self.assertEqual(loud.sensor, forced.sensor)
        self.assertEqual(cancelled.marks, loud.marks[:-1])
        self.assertEqual(cancelled.alarms, ())


if __name__ == "__main__":
    unittest.main()
