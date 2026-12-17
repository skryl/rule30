from itertools import product
from unittest import TestCase

from research.copper.atlas.copper_atlas import compile_table, reduced, source
from research.general.rule30.rule30 import Program, words


class TestCopperAtlas(TestCase):
    def test_dispatch(self):
        p = Program(("0110", "01", ""))
        self.assertEqual(len(compile_table(p).rules), 72)
        for w in words(3):
            c = 72*len(w)
            for a, b in product((0, 1), repeat=2):
                g = source(p, w, a, b, steps=35)
                self.assertEqual((g.first, g.command), (c+7, 2*c+10))
                self.assertEqual(g.birth, None if a and b else c+(6 if a else 3))
                if not (a and b):
                    self.assertEqual(g.stop, g.entry+24*len(w))
                self.assertLess(g.book, g.tick)

    def test_marker_is_not_payload_halt(self):
        quiet = source(Program(("",)), "0110", 1, 1)
        self.assertIsNone(quiet.birth)
        self.assertEqual(quiet.stop, quiet.entry+96)
        live = source(Program(("11",)), "1", 1, 1, steps=100)
        self.assertIsNone(live.birth)
        self.assertIsNone(live.stop)

    def test_physical_array(self):
        example = (126, 124, 123, 121, 120, 118, 115, 114)
        self.assertEqual(reduced("011011", check_alarm=True), (example,)*4)
        for w in words(5):
            for pins in reduced(w):
                self.assertEqual(len(pins), len(w)+2)
                self.assertTrue(all(b < a for a, b in zip(pins, pins[1:])))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            source(Program(("",)), "1", 2, 1)
        with self.assertRaises(ValueError):
            reduced("1"*11)
