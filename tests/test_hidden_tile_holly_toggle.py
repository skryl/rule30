import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_home.hidden_tile_holly_home import load
from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import (
    GATE, IN, OUT, ROTATE, XOR, compile_turn, replay, switches,
)
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


class ToggleTests(unittest.TestCase):
    def test_all_tables(self):
        for mask in range(256):
            self.assertEqual(len(compile_turn(mask)), 7+792)
            for j in range(8):
                v = IN[j % 4][j // 4]
                for a, b, merge in switches(mask):
                    v = b if v == a else a if v == b and not merge else v
                self.assertEqual(v, IN[j % 4][mask >> j & 1])

    def test_errors(self):
        for bits, tables in (("101", []), ("020", [1]), ("100", [-1]), ("101", [256])):
            with self.assertRaises(ValueError):
                replay(bits, tables)
        with self.assertRaises(ValueError):
            replay("101", [XOR], flip=1)

    def test_sixteen_contacts(self):
        west = load(GATE, "", "python")
        for q, pair in enumerate(IN):
            for b, i in enumerate(pair):
                row = Row(west+packet(i), -len(west), right="001101")
                for v in (0, 1):
                    flip = (141, -58) if v != b else None
                    _, (pin, out) = sample(row, [(141, -58, 1), (234, -108, 11)],
                                           "python", flip=flip)
                    self.assertEqual(pin, str(b))
                    self.assertTrue(out.startswith(packet(OUT[q][v])))


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class ToggleReplayTests(unittest.TestCase):
    def test_all_triples(self):
        for j in range(8):
            bits = f"{j:03b}"
            for change in (None, 0):
                result = replay(bits, [ROTATE], flip=change, right="110010")
                self.assertEqual(result.pins, (j >> 2,))
                self.assertEqual(result.packets, (bits, bits[1:]+str((j >> 2) ^ (change == 0))))

    @unittest.skipUnless(os.getenv("TOGGLE_FULL") == "1", "set TOGGLE_FULL=1 for longer runs")
    def test_linear_feedback(self):
        live = replay("100", [XOR]*7, scan=True)
        self.assertEqual(live.packets, ("100", "001", "010", "101", "011", "111", "110", "100"))
        self.assertEqual(live.pins, (1, 0, 1, 1, 1, 0, 0))
        self.assertEqual(live.starts, ())
        edited = replay("100", [XOR]*4, flip=0, scan=True)
        self.assertEqual(edited.packets, ("100", "000", "000", "000", "000"))
        self.assertEqual(edited.starts, (70502, 140039, 209576))


if __name__ == "__main__":
    unittest.main()
