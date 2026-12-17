import unittest

from research.flare.first.flare_first import bit, step
from research.flare.inverter.flare_inverter import TICK, build, inspect, location, past, source
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class Inverter(unittest.TestCase):
    def test_two_histories(self):
        for t in (0, 1, 9, 63, 95):
            for z in (0, 1, 1024, 1305791):
                v, w = past(z, t)
                a = z
                for i in range(t):
                    self.assertEqual((v >> i) & 1, a & 1)
                    self.assertEqual((w >> i) & 1, (a >> 1) & 1)
                    a = step(a)

    def test_direct_and_flipped_sensors(self):
        for backend in ("auto", "python"):
            for t in (0, 3, 17):
                for z in (0, 1, 0b10101101011110):
                    x = build(z, t)
                    g = inspect(x, z, t, backend)
                    self.assertEqual(g.raw, 1-g.inverted)
                    self.assertEqual(g.site, location(t))
                    self.assertEqual(g.first_pair, None if g.raw else g.through)
                    self.assertEqual(g.flipped, g.through if g.raw else None)

    def test_cutoff(self):
        t = 140
        z = source("10")
        x = build(z, t)
        # Directly replay every possible non-clock cell in the western
        # terminal half. Farther west the full cone lies in the clock.
        lo = x.start-t-2
        hi = location(t)-10
        _, (actual,) = sample(x, [(t+1, lo, hi-lo)])
        expected = "".join(str(bit(38+i+39*(t+1))) for i in range(lo, hi))
        self.assertEqual(actual, expected)
        self.assertEqual(inspect(x, z, t).site, location(t))

    def test_real_contact_rays(self):
        from research.compass.tally.compass_tally import evolve
        for raw in ("01", "10"):
            z = source(raw)
            self.assertEqual(evolve(z, TICK) & 1, int(raw == "01"))
            self.assertEqual(evolve(z, TICK-65536) & 1, int(raw == "01"))
        self.assertNotEqual(source("01") % 4, source("10") % 4)

    def test_validation(self):
        for z, t in [(-1, 1), (1, -1)]:
            with self.assertRaises(ValueError):
                build(z, t)
        with self.assertRaises(ValueError):
            source("11")
        with self.assertRaises(AssertionError):
            inspect(Row("1"), 0, 0)


if __name__ == "__main__":
    unittest.main()
