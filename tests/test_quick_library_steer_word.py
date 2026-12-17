import random
import unittest

from research.general.orbits import orbits
from research.quick_library.steer_word import quick_library_steer_word as m
from research.quick_library.steer.quick_library_steer import strip, bits


class GrowingWord(unittest.TestCase):
    def test_header_choices(self):
        # Exactly twelve fresh cells in the cone of the updated header.
        left = strip(-22, 22)
        for w in range(4096):
            x = int((left+bits(m.CRUISE, 30)+bits(w, 12))[::-1], 2)
            for _ in range(11):
                x ^= (x >> 1) | (x >> 2)
            new = m.BRAKE if m.trigger(w) else m.CRUISE
            self.assertEqual(bits(x, 42), strip(-12, 12)+bits(new, 30))

    def test_lengths_and_inverse(self):
        rng = random.Random(137)
        for n in range(90):
            w = rng.getrandbits(n)
            v = m.advance(w)
            self.assertEqual(v.bit_length(), 10+w.bit_length())
            self.assertEqual(m.undo(v), w)

    def test_brake_modes(self):
        for w, dt, j, first in [(19, 142, 7, 156), (37, 153, 8, 168), (69, 142, 7, 156)]:
            self.assertEqual(m.replay(w, 1)[1:], (0, first))
            _, raw = orbits.sample(m.seed(w), [(dt, j-137, 141)])
            self.assertEqual(raw, [strip(-137, 137)+bits(8, 4)])

    def test_delayed_read(self):
        a, b = 116152, 116152 ^ (1 << 113)
        x, y = m.seed(a), m.seed(b)
        self.assertEqual([i for i in range(19, 164) if x[i] != y[i]], [162])
        self.assertEqual(m.replay(a, 18)[1:], (None, None))
        self.assertEqual(m.replay(a, 19)[1:], (18, 418))
        self.assertEqual(m.replay(b, 60)[1:], (None, None))
        for _ in range(18):
            a, b = m.advance(a), m.advance(b)
        self.assertTrue(m.trigger(a))
        self.assertEqual(b % 4, 2)

    def test_random_orbits(self):
        rng = random.Random(681)
        for _ in range(45):
            m.replay(rng.getrandbits(rng.randrange(1, 160)), 25)

    def test_escape(self):
        for w in [0, 2, 0xAA, (1 << 190) + 2]:
            self.assertEqual(m.replay(w, 45)[1:], (None, None))

    def test_arguments(self):
        for f in [m.advance, m.seed]:
            with self.assertRaises(ValueError):
                f(-1)
        with self.assertRaises(ValueError):
            m.replay(0, 0)
        with self.assertRaises(ValueError):
            m.undo(0)


if __name__ == "__main__":
    unittest.main()
