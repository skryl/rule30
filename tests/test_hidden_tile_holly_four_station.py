import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_four_ring.hidden_tile_holly_four_ring import CODE, advance
from research.hidden_tile.holly_four_station.hidden_tile_holly_four_station import NIBBLES, compile_turn, replay
from research.hidden_tile.holly_home.hidden_tile_holly_home import ARRIVE, load
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


class StationTests(unittest.TestCase):
    def test_schedule(self):
        for op in "NC":
            self.assertEqual(len(compile_turn(op)), 799)
            out = [int(advance(f"{bits:04b}", op), 2) for bits in NIBBLES]
            self.assertEqual(set(out), set(NIBBLES[:5]))

    def test_errors(self):
        for bits, program in (("0100", ""), ("1111", "N"), ("0100", "A")):
            with self.assertRaises(ValueError):
                replay(bits, program)
        with self.assertRaises(ValueError):
            replay("0100", "N", flip=1)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class StationReplayTests(unittest.TestCase):
    def test_all_words(self):
        shells, _ = words()
        for op in "NC":
            west = load(compile_turn(op)[7:], "", "auto")
            for i, v in enumerate(NIBBLES):
                row = Row(west+packet(ARRIVE[i]), -len(west), right="110010")
                for flip in (None, (4771, -2181)):
                    _, (pin, out) = sample(row, [(4771, -2202, 30), (10296, -4752, 11)],
                                           "auto", flip=flip)
                    self.assertTrue(pin.startswith(shells[CODE[v]]))
                    used = 12 if flip and v == 4 else v
                    target = int(advance(f"{used:04b}", op), 2)
                    self.assertTrue(out.startswith(packet(NIBBLES.index(target))))

    def test_cycle_and_one_cell(self):
        live = replay("0100", "NNNN", right="110010", scan=True)
        self.assertEqual(live.packets, ("0100", "1001", "0010", "0100", "1001"))
        self.assertEqual(live.starts, ())
        stop = replay("1100", "NNNN", right="011", scan=True)
        self.assertEqual(stop.packets, ("1100", "1000", "0000", "0000", "0000"))
        self.assertEqual(stop.starts, (140039, 209576))
        edit = replay("0100", "NNNN", right="110010", scan=True, flip=0)
        self.assertEqual(edit.packets, ("0100",)+stop.packets[1:])
        self.assertEqual(edit.starts, stop.starts)
        self.assertEqual(edit.column, stop.column)
        changes = [(t, x, y) for t, (x, y) in enumerate(zip(live.column, stop.column))
                   if x != y]
        self.assertEqual(changes, [(140365, "1", "0"), (209902, "1", "0")])

    def test_program_change(self):
        stop = replay("0100", "CNN", scan=True)
        self.assertEqual(stop.packets, ("0100", "1000", "0000", "0000"))
        self.assertEqual(stop.starts, (140039,))


if __name__ == "__main__":
    unittest.main()
