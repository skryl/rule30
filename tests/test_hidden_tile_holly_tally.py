import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_home.hidden_tile_holly_home import load
from research.hidden_tile.holly_tally.hidden_tile_holly_tally import IN, OUT, compile_turn, gate, replay
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


class TallyTests(unittest.TestCase):
    def test_schedule(self):
        left, right = (compile_turn(b) for b in (0, 1))
        self.assertEqual((len(left), len(right)), (799, 799))
        self.assertEqual([(k, x ^ y) for k, (x, y) in enumerate(zip(left, right))
                          if x != y], [(403, 1 << 14)])
        for j, i in enumerate(IN):
            self.assertEqual(OUT[i][1], OUT[IN[(j+1) % 8]][0])

    def test_errors(self):
        for bits, pulses in (("101", []), ("020", [1]), ("100", [-1]), ("101", [2])):
            with self.assertRaises(ValueError):
                replay(bits, pulses)
        with self.assertRaises(ValueError):
            replay("101", [1], flip=1)

    def test_sixteen_contacts(self):
        observations = set()
        for b in (0, 1):
            west = load(gate(b), "", "python")
            for i in IN:
                row = Row(west+packet(i), -len(west), right="001101")
                for v in (0, 1):
                    flip = (234, -113) if v != b else None
                    _, (pin, out) = sample(row, [(234, -113, 13), (325, -150, 11)],
                                           "python", flip=flip)
                    observed = pin[0]+pin[9]+pin[11:13]
                    observations.add(observed)
                    self.assertEqual(observed, f"{b}{i:03b}")
                    self.assertTrue(out.startswith(packet(OUT[i][v])))
        self.assertEqual(len(observations), 16)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class TallyReplayTests(unittest.TestCase):
    def test_carry(self):
        live = replay("110", (1, 1, 0), right="110010", scan=True)
        self.assertEqual(live.packets, ("110", "111", "000", "000"))
        self.assertEqual(live.pins, (1, 1, 0))
        self.assertEqual(live.starts, (140039,))
        edited = replay("110", (1, 1, 0), right="110010", scan=True, flip=1)
        self.assertEqual(edited.packets, ("110", "111", "111", "111"))
        self.assertEqual(edited.pins, (1, 1, 0))
        self.assertEqual(edited.starts, ())


if __name__ == "__main__":
    unittest.main()
