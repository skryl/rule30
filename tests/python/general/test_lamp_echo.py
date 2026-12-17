"""Use of the freshly written OR register before two fixed readouts."""
import unittest

from research.general.lamp_echo import lamp_echo as echo


class TestLampEcho(unittest.TestCase):
    def test_remote_or(self):
        p, q = [echo.echo(b) for b in (0, 1)]
        self.assertEqual(p.low[:3], (4287, 4319, 4351))
        self.assertEqual(q.low[:2], (4287, 4343))
        for t in range(4263, 4319, 8):
            self.assertEqual(p.sample(t, 1, 5), q.sample(t, 1, 5))
        self.assertEqual(p.sample(4319, 1, 5) ^ q.sample(4319, 1, 5), 8)
        self.assertEqual(p.changes, ())
        self.assertEqual(q.changes, ())

    def test_independent_comparison_settings(self):
        for b in (0, 1):
            for s in (0, 1):
                for v in (0, 1):
                    t = echo.run(14, 1, b, settings=((4274, s), (4327, v)))
                    expected = ([(4274, 20)] if s != b else []) + ([(4327, 1)] if s != v else [])
                    self.assertEqual(t.changes, tuple(expected))
                    self.assertEqual(t.sample(4327, 1, 5), v + 10*s)
                    self.assertEqual(t.sample(4343, 3), 1-v)
                    self.assertEqual(t.sample(4359, 3), s & v)
                    self.assertEqual(t.sample(4367, 1, 2), 3*int(v <= s))

    def test_free_half_adder(self):
        for a in (0, 1):
            for b in (0, 1):
                t = echo.adder(a, b)
                self.assertFalse(t.changes)
                self.assertEqual((4343 in t.low, 4423 in t.low), (a ^ b, a & b))
                self.assertEqual(t.sample(4343, 5), 1-(a & b))
                self.assertEqual(t.sample(4344, 3, 2), (a | b) + 2*(a ^ b))
                self.assertEqual(t.sample(4359, 1, 2), 3*(a ^ b))

    def test_reused_register(self):
        for a in (0, 1):
            for b in (0, 1):
                for v in (0, 1):
                    t = echo.run(15, a, b, settings=((4327, v),))
                    self.assertEqual(t.sample(4327, 2), a | b)
                    self.assertEqual(t.sample(4327, 4), a | b)
                    self.assertEqual(4343 in t.low, v & (1-(a & b)))

    def test_spacing(self):
        for n in (0, 1, 2, 3, 42, 107, 1024):
            self.assertGreaterEqual(echo.width(n), 965+13*n)
        suffix = (1 << 907) | 0x4974
        for a in (0, 1):
            for b in (0, 1):
                self.assertEqual(echo.adder(a, b, 0).low, echo.adder(a, b, suffix).low)
        for b in (0, 1):
            self.assertEqual(echo.echo(b, 0).low, echo.echo(b, suffix).low)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            echo.run(3, 1, 1)
        with self.assertRaises(ValueError):
            echo.width(-1)
        with self.assertRaises(ValueError):
            echo.run(14, 1, 1, settings=((4275, 0),))


if __name__ == "__main__":
    unittest.main()
