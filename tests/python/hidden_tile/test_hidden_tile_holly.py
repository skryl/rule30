"""Three-bit transformations and full-cone replays."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import board, commands, compile_table, packet, replay
from research.general.orbits.orbits import EXE
from research.general.recurrent.recurrent import _evolve


class Keys(unittest.TestCase):
    def test_transpositions_and_merges(self):
        for a in range(8):
            for b in range(8):
                for merge in (False, True):
                    qs = commands(a, b, merge)
                    self.assertEqual(len(qs), 99)
                    for i in range(8):
                        v = b if i == a else a if i == b and not merge else i
                        data = int((packet(i)+"01101"*6)[::-1], 2)
                        for q in qs:
                            data = _evolve((data << 19) | q, 13)
                        self.assertEqual(data % (1 << len(packet(v))), int(packet(v)[::-1], 2))

    def test_inputs(self):
        for i in range(8):
            p = packet(i)
            self.assertEqual(p[4]+p[6]+p[7], format(i, "03b"))
            self.assertEqual(replay((), i), (i,))
        with self.assertRaises(ValueError):
            list(compile_table((0, 1)))
        with self.assertRaises(ValueError):
            list(compile_table((8,)*8))
        with self.assertRaises(ValueError):
            board((), -1)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Cone(unittest.TestCase):
    def test_orbits(self):
        fs = ((0, 2, 4, 6, 1, 3, 5, 7), (7, 7, 4, 5, 1, 0, 4, 2), (0,)*8)
        rows = [board(fs, i) for i in range(8)]
        self.assertEqual(len({r.data[:-len(packet(i))] for i, r in enumerate(rows)}), 1)
        for i in range(8):
            v = fs[0][i]
            self.assertEqual(replay(fs, i, right="11001"), (i, v, fs[1][v], 0))


if __name__ == "__main__":
    unittest.main()
