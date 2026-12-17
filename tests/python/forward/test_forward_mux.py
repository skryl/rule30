"""Independent data settings, conditional changes and physical mux sensitivity."""
from itertools import product
import unittest

from research.forward.mux.forward_mux import (CYCLE, DURATIONS, MUX_STEM, OFFSET, Word, advance,
                         multiplexer, native, phase, read)
from research.forward.quarter.forward_quarter import Orbit, bit
from research.general.orbits.orbits import EXE
from research.general.ring_scan.ring_scan import bits, direct


class ForwardMux(unittest.TestCase):
    def test_all_writes(self):
        for p, t, c in product(range(4), range(16), range(2)):
            w = Word(*bits(t, 4))
            x = w.seed(p, c, 0x2351)
            self.assertEqual((phase(x), read(x)), (p, w))
            y = advance(x, compare=True)
            self.assertEqual(y, direct(x, 54, DURATIONS[p]))
            z = read(y)
            self.assertEqual((w.left ^ z.left)+(w.right ^ z.right), 1)
            self.assertLessEqual((w.z ^ z.z)+(w.d ^ z.d), 1)

    def test_cycle(self):
        for t in range(16):
            w = Word(*bits(t, 4))
            x = w.seed()
            for _ in range(4):
                x = advance(x)
            self.assertEqual(read(x), w.cycle())
            self.assertEqual(read(x).right, 1-w.right)
            self.assertEqual(read(x).left, 1-w.left)

    def test_clock(self):
        self.assertEqual(direct(6953, 54, 1588), Word(0, 0, 0, 0).seed())
        x = Word(0, 1, 1, 0).seed(scratch=1)
        y = x
        for _ in range(16):
            y = advance(y)
        self.assertEqual(x ^ y, 1 << 53)
        self.assertEqual(Orbit(x, 8).markers[7], 53)

    def test_mux_inputs(self):
        for t in range(32):
            y = MUX_STEM | (t << 49)
            z = multiplexer(y)
            self.assertEqual(bit(y ^ z, 53), bit(y, 51) if bit(y, 50) else 1-bit(y, 49))
            for j, diff in ((49, 1-bit(y, 50)), (50, bit(y, 49) == bit(y, 51)), (51, bit(y, 50))):
                changed = multiplexer(y ^ (1 << j))
                self.assertEqual(bit(z ^ changed, 53), diff)

    def test_shift(self):
        x = Word(0, 0, 0, 0).seed()
        y = direct(x, 54, OFFSET)
        for _ in range(4):
            self.assertEqual(y, direct(x, 54, OFFSET))
            x = direct(x, 54, CYCLE)
            y = multiplexer(y)

    def test_fresh_choice(self):
        x = Word(0, 0, 0, 0).seed()
        values = []
        times = []
        t = 0
        for _ in range(5):
            p = phase(x)
            values.append(read(x).values)
            times.append(t+read(x).gap(p))
            t += DURATIONS[p]
            x = advance(x)
        self.assertEqual(times, [314, 9764, 21828, 29416, 32968])
        self.assertEqual(values, [(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0),
                                  (0, 1, 1, 1), (1, 1, 1, 1)])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for a physical comparison")
    def test_native(self):
        native(Word(0, 0, 0, 0).seed())
        native(Word(1, 1, 1, 0).seed(scratch=1))

    def test_invalid(self):
        for f in (phase, advance, multiplexer):
            with self.assertRaises(ValueError):
                f(0)
        with self.assertRaises(ValueError):
            Word(2, 0, 1, 0)


if __name__ == "__main__":
    unittest.main()
