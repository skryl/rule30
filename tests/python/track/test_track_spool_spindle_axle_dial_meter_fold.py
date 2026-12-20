"""Verify the timing-only handoff and the downstream physical NOT."""

from itertools import product
import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import spindle_axle_dial_meter_fold as fold


class Fold(unittest.TestCase):
    def test_return_period(self):
        value = fold.MASK << 24 | fold.PRELOAD
        repeat_at = []
        for i in range(8*64+9):
            value |= fold.SEAM << 144
            for t in range(12):
                if i*12+t >= 102 and (i*12+t-102) % 96 == 0:
                    if value % (1 << 24) == fold.NOT:
                        repeat_at.append(i*12+t)
                value ^= value >> 1 | value >> 2
            value %= 1 << 144
        self.assertEqual(repeat_at, [102, 6246])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for timing-only handoff")
    def test_both_phases(self):
        dates = []
        for b in range(2):
            x = fold.layout(f"00{b}00", "1", [])
            z = fold.observe(x)
            dates.append(z.normalized_tick)
            self.assertEqual(z.packet_tick, x.start+12*b)
            self.assertEqual((z.bit, z.displayed, z.final_word), (b, b, fold.Q[b]))
            changed = fold.intervention(x)
            self.assertEqual(changed.packet_tick, z.packet_tick)
            self.assertEqual(changed.displayed, 1-b)
        self.assertEqual(dates[0], dates[1])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for variable timing")
    def test_positive_sum(self):
        for d, sign in product(range(2), [0, 1]):
            x = fold.layout("00100", "1", [(10, d, sign)])
            z = fold.observe(x)
            self.assertEqual(z.signed_sum, d*sign)
            self.assertEqual(z.normalized_tick-x.start, 102+6144*d*sign)
            self.assertEqual((z.bit, z.displayed), (d, d))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for signed timing")
    def test_cancellation(self):
        x = fold.layout("00100", "1", [(12, 0, 1), (12, 0, -1)])
        z = fold.observe(x)
        self.assertEqual((z.signed_sum, z.bit, z.displayed), (0, 1, 1))
        self.assertEqual(z.normalized_tick, x.start+102)


if __name__ == "__main__":
    unittest.main()
