from unittest import TestCase

from research.copper.echo.copper_echo import guard, reduced, source
from research.general.rule30.rule30 import Program, words


class TestCopperEcho(TestCase):
    def test_live_copies(self):
        p = Program(("11",))
        for a in (0, 1):
            self.assertEqual(guard(p, a)[:6], ("011010", "010111")[a])
            r = source(p, "1", a, 3)
            self.assertEqual(r.birth, (3, None)[a])
            self.assertEqual([len(x) for x in r.payload], [2, 4, 8, 16, 32])
            self.assertEqual(r.second-r.first, 24*17)
            self.assertLess(r.book, r.tick)

    def test_empty_payload(self):
        for a in (0, 1):
            r = source(Program(("", "")), "0110", a, 8)
            self.assertEqual(r.payload, ("",)*10)
            self.assertEqual(r.second-r.first, 48)

    def test_physical(self):
        for a in (0, 1):
            for v in words(4):
                pins = reduced(a, v)
                self.assertEqual(len(pins), len(v)+4)
                self.assertTrue(all(i > j for i, j in zip(pins, pins[1:])))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            source(Program(("1",)), "", 1, -1)
        with self.assertRaises(ValueError):
            reduced(0, "01x")
