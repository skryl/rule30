"""A moving register writes, rereads and stops on an actual charge count."""

from itertools import product
import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import spindle_axle_dial_meter_beat as beat
from research.track.spool import spindle_axle_dial_meter_fold as fold


class Beat(unittest.TestCase):
    def test_idle_orbit(self):
        for register, preload in enumerate(beat.PRELOAD):
            x = fold.MASK << 52 | preload
            first = None
            for t in range(4*6144+103):
                if t % 12 == 0:
                    x = x % (1 << 172) | fold.SEAM << 172
                if t % 6144 == 102:
                    self.assertEqual(2*(x & 1)+(x >> 1 & 1), (register-t//6144) % 4)
                    if first is None:
                        first = x
                x ^= x >> 1 | x >> 2
            self.assertEqual(x, first ^ (first >> 1 | first >> 2))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for controlled negation")
    def test_terminal(self):
        for register, bit in product(range(4), range(2)):
            x = beat.layout(f"00{bit}00", "1", [], register)
            _, value, (z,) = beat.observe(x)
            self.assertEqual(value, bit)
            self.assertEqual((z.initial, z.read_low), (register, register % 2))
            self.assertEqual((z.marker, z.stop), (bit, 1-bit))
            self.assertEqual(z.output, (register-1 if bit else -register) % 4)
            other = beat.observe(x, edit="release")[2][0]
            self.assertEqual(other.output & 1, 1-(z.output & 1))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for repeated carry")
    def test_carry(self):
        x = beat.layout("00100", "1", [(12, 0, 1)]*2, 1)
        _, b, visits = beat.observe(x)
        self.assertEqual(b, 1)
        self.assertEqual([v.initial for v in visits], [1, 0, 3])
        self.assertEqual([v.output for v in visits], [0, 3, 2])
        self.assertEqual([v.packet for v in visits], [fold.Q[1], fold.Q[0], fold.Q[1]])
        _, b, changed = beat.observe(x, edit="low")
        self.assertEqual(b, 1)
        self.assertEqual([v.initial for v in changed], [1, 3, 2])
        self.assertEqual([v.read_low for v in changed], [0, 1, 0])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for recurring marker")
    def test_contact(self):
        x = beat.layout("00100", "1", [(12, 0, 1)], 0, close=True)
        _, b, (v, w) = beat.observe(x)
        self.assertEqual(b, 0)
        self.assertEqual(v.output, w.initial)
        self.assertEqual((v.marker, w.marker, w.output), (1, 0, 1))
        _, _, (p, q) = beat.observe(x, edit="write")
        self.assertEqual(p, v)
        self.assertEqual((q.initial, q.output, q.marker), (1, 3, 0))


if __name__ == "__main__":
    unittest.main()
