import unittest

from research.compass.siren_repeat.compass_siren_repeat import choose, opening, replay, FLAG, P
from research.general.orbits.orbits import EXE


class TestRepeat(unittest.TestCase):
    def test_every_odd_clock(self):
        for period in (1, 3, 5, 7, 9, 11, 13, 143, 455, 10079):
            for start, jump in ((3, 1), (2484, 32*P), (2**512+17, 2**377)):
                for skip in (0, 11, 10000003):
                    for phase in (0, 9, 17, period-1):
                        i = opening(start, jump, skip, period, phase)
                        self.assertIn(i, range(skip, skip+period))
                        self.assertEqual((start+jump*i) % period, phase % period)
        for args in ((1, 2, 0, 6, 1), (1, 6, 0, 7, 1), (1, 2, -1, 3, 1)):
            with self.assertRaises(ValueError):
                opening(*args)

    def test_tuning(self):
        # Every possible antiperiod-16 tap pattern, without assuming
        # any of the extra structure of the particular clock.
        for x in range(1 << 16):
            w = f"{x:016b}{x ^ 65535:016b}"
            e, d = choose(w+w[:2])
            self.assertTrue(w[e] == w[e-4] == w[d] == w[(d+2)%32] == "1")
            self.assertEqual(w[(d+16)%32]+w[(e+16)%32], "00")
        with self.assertRaises(ValueError):
            choose("1"*34)

    def test_cells(self):
        out = replay(145, "frame")
        self.assertEqual((out.guard, out.delay, out.ray), (3, 2, -25))
        self.assertEqual(out.readings[""], "0"*out.count)
        for w in ("", "0000", "1000", FLAG):
            for a, b in zip(out.checks[w], out.readings[w], strict=True):
                self.assertEqual(a+b == "00", w == FLAG)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the full cone")
    def test_whole_cone(self):
        fast = replay(289)
        plain = replay(289, "frame")
        self.assertEqual((fast.readings, fast.checks), (plain.readings, plain.checks))


if __name__ == "__main__":
    unittest.main()
