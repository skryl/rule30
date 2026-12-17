"""A single unmarked orbit, repeated local gates and a live zero test."""

import unittest

from research.double_tape.probe_supply.double_tape_probe_supply import BASE, orbit, seed
from research.general.orbits.orbits import sample


class Supply(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.x = orbit(2, 10*BASE)

    def test_source(self):
        x = self.x
        self.assertEqual(x.taps, (-12, -16, -17))
        windows = [(t, t-17, 17) for t in range(80)]
        for flip in (None, (27, 27-11)):
            y = x if flip is None else x.flip(-11, 27)
            bits = sample(seed(), windows, "python", flip=flip)[1]
            for t, word in enumerate(bits):
                # sample records the current row immediately before a flip.
                observed = x if flip and flip[0] == t else y
                self.assertEqual(word, "".join(str(observed.bit(j, t)) for j in range(-17, 0)))

    def test_live_zero(self):
        x = self.x
        for k, j in enumerate(x.taps):
            for a in range(8):
                zero = a % (1 << k) == 0
                self.assertEqual(x.test(k, a), zero)
                if zero:
                    word = x.window(k, a*BASE)
                    self.assertEqual(int(word[0]), a >> k & 1)
                    self.assertNotEqual(word[-1], word[0])
                    later = (a+(1 << k))*BASE
                    if later <= x.ticks:
                        self.assertEqual(int(word[-1]), x.bit(j, later))

    def test_all_pairs(self):
        x = self.x
        for k in range(2):
            c = x.contact(k)
            j, i = c.lower, c.upper
            for b in (0, 1):
                for d in (0, 1):
                    a = c.date(b, d)
                    t = a+c.offset
                    z = a+c.stage
                    self.assertEqual((x.bit(j, a), x.bit(i, a)), (b, d))
                    self.assertEqual(x.gate(i, t), b ^ c.control_xor)
                    self.assertEqual(x.bit(i, t), d ^ c.receiver_xor)
                    self.assertEqual(x.bit(i, t+1), x.bit(i, t) ^ x.gate(i, t))
                    self.assertEqual((x.bit(j, z), x.bit(i, z)), (1-b, d ^ b ^ c.prior))

    def test_contact_and_intervention(self):
        x = self.x
        c = x.contact(0)
        self.assertEqual((c.prior, c.control_xor, c.receiver_xor, c.offset),
                         (0, 1, 0, BASE-4))
        t = c.stage+c.offset+1
        self.assertEqual((t, t+c.upper), (1034237, 1034221))
        y = x.flip(c.upper, t)
        self.assertEqual((x.bit(c.upper, 2*BASE), y.bit(c.upper, 2*BASE)), (1, 0))
        self.assertEqual(x.window(2, 4*BASE), "1111110")
        self.assertEqual(y.window(2, 4*BASE), "1010101")

    def test_natural(self):
        x = self.x
        for k in (1, 2):
            for i in range(k):
                t = (BASE << k)+(BASE << i)
                self.assertFalse(x.test(k, t // BASE))
                self.assertEqual(x.bit(x.taps[i], t), 1)

    def test_arbitrary_storage(self):
        x = self.x
        for j in (-8, -11, -12, -15, -16, -17):
            y = x.flip(j, 0)
            for k, i in enumerate(x.taps):
                for a in (0, 1 << k):
                    self.assertEqual(y.test(k, a), j <= i)

    def test_bounds(self):
        with self.assertRaises(ValueError):
            orbit(3, BASE)
        with self.assertRaises(ValueError):
            self.x.window(1, self.x.ticks)
        with self.assertRaises(ValueError):
            self.x.contact(0).date(2, 1)
