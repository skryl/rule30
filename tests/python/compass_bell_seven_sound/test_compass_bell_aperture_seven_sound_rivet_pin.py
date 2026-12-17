import unittest

from research.compass_bell_seven_sound.rivet_pin.compass_bell_aperture_seven_sound_rivet_pin import (
    WORD, base, board, first, mask, packed, replay, shift,
)
from research.general.rule30.rule30 import Row


class Pin(unittest.TestCase):
    def test_mask(self):
        self.assertEqual(mask(WORD, 65, 32), (0x82D6, 0x1FFFF))
        self.assertEqual(mask(WORD | 1 << 64, 65, 32), (0x579B3, 0xFFFFF))

    def test_fresh_pin(self):
        a = board(Row("0", right="10111"), 0, 0, 0)
        b = board(Row("1", right="10111"), 0, 0, 0)
        self.assertEqual((a.start, a.left, a.right), (b.start, b.left, b.right))
        self.assertEqual(int(a.data[::-1], 2) ^ int(b.data[::-1], 2),
                         1 << (base(0, 0)+34-a.start))
        self.assertEqual(first(0, 0), 6101)

    def test_cone(self):
        x = Row("110101100101", -4, "10111", "00100111")
        for d, t, n in ((-4, 0, 0), (9, 0, 1), (4, 2, 2), (-1, 7, 0), (18, 9, 1), (-32, 27, 0)):
            initial = board(x, d, t, n)
            r = packed(x, d-t, 2*t+333)
            self.assertEqual(packed(initial, base(t, n)+34-t, 2*t+333), r)
            for _ in range(t):
                r = shift(r)
            stamp = first(t, n)
            for flip in (False, True):
                z = replay(initial, t, n, through=stamp+28, flip=flip)
                self.assertEqual(z.pin, (r & 1) ^ flip)
                self.assertEqual(z.clock.highs, tuple(range(4, stamp if z.pin else stamp+29, 13)))
                if z.pin:
                    self.assertEqual((z.contact, z.launch), (0xAF366, 0xADB))
                    self.assertEqual(z.clock.horizontal, stamp)
                    self.assertEqual(z.clock.vertical, stamp+19)
                else:
                    self.assertEqual(z.contact & 0x3FFFF, 0x105AC)
                    self.assertIsNone(z.clock.horizontal)
                    self.assertIsNone(z.clock.vertical)

    def test_invalid(self):
        for t, n in ((-1, 0), (3, -2)):
            with self.assertRaises(ValueError):
                board(Row("0"), 0, t, n)
        with self.assertRaises(ValueError):
            replay(Row("0"), 7, 0, through=40)
