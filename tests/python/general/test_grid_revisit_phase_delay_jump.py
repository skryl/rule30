"""A first-hit sweep and a live indirectly addressed unary instruction."""

import unittest

from research.general.grid_revisit import grid_revisit_phase_delay_jump as jump
from research.general.orbits.orbits import EXE
from research.hidden_tile.follow import hidden_tile_follow_unary as unary


class Layout(unittest.TestCase):
    def test_fixed_tails(self):
        x = jump.install("1", "0", "10", "00", {3: "1N"})
        y = jump.install("", "", "", "", {})
        self.assertEqual((len(x.left), len(x.right)), (169422, 485418))
        self.assertEqual(x.right, y.right)
        for i in range(-200000, -100000, 173):
            self.assertEqual(x[i], y[i])
            self.assertEqual(y[i], y[i-169422])
        self.assertEqual(x[jump.pin(0)], 1)
        self.assertEqual(x[jump.pin(1)], 0)
        p = jump.install("1", "0", "10", "11", {3: "1N"})
        self.assertEqual((x.left, x.right), (p.left, p.right))
        self.assertEqual(int(x.data[::-1], 2) ^ int(p.data[::-1], 2),
                         1 << (jump.pin(0)-x.start))

    def test_raw_memory(self):
        for value in "01":
            for op in "HN01":
                entries = {n: value+op for n in range(1, 18)}
                row = jump.install("", "", "", "", entries)
                for j in entries:
                    self.assertEqual(row[jump.site(j)], int(value))
                    code = sum(row[jump.opcode(j)+i] << i for i in range(4))
                    phase = (31+64*j)%34
                    words = {(unary.fields(a)[phase] >> 1059) % 16: a for a in "HN01"}
                    self.assertEqual(len(words), 4)
                    self.assertEqual(words[code], op)

    def test_errors(self):
        with self.assertRaises(ValueError):
            jump.install("0", "11", "", "", {})
        with self.assertRaises(ValueError):
            jump.install("", "", "1", "", {})
        with self.assertRaises(ValueError):
            jump.install("", "", "", "", {1: "1X"})
        with self.assertRaises(ValueError):
            jump.install("", "", "", "", {0: "1H"})
        with self.assertRaises(ValueError):
            jump.replay("", "", "", "", {}, count=-1)


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Orbit(unittest.TestCase):
    def test_table(self):
        entries = {10: "0N", 11: "1H", 12: "01", 13: "10"}
        h = jump.replay("", "", "1", "1", entries, count=4)
        self.assertEqual((h.first_tick, h.word), (100160, "01000000100101100"))
        self.assertEqual(h.readings, ("01", "11", "01", "10"))
        g = jump.replay("", "", "1", "1", entries, count=2, flip=True)
        self.assertEqual((g.first_tick, g.word), (h.first_tick, h.word))
        self.assertEqual(g.readings, ("00", "11"))

    def test_off(self):
        for f, z in (("0", "0"), ("1", "0"), ("0", "1")):
            h = jump.replay("", "", f, z, {10: "1N"})
            self.assertIsNone(h.first_tick)


if __name__ == "__main__":
    unittest.main()
