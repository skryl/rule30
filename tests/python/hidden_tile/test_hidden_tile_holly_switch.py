"""Holly input pins and the missing beat from the six-rule program."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_switch.hidden_tile_holly_switch import ENCODE, PINS, RULES, TAPES, board, command, replay, source
from research.general.orbits.orbits import EXE


class Loading(unittest.TestCase):
    def test_program(self):
        self.assertEqual(sorted(ENCODE), list(range(8)))
        for tape in TAPES:
            seq = source(tape, 15)
            for k, (w, v) in enumerate(zip(seq, seq[1:])):
                transition = command(RULES[k % len(RULES)])
                self.assertEqual(transition[ENCODE[TAPES.index(w)]], ENCODE[TAPES.index(v)])


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Orbit(unittest.TestCase):
    def test_only_input_sites_change(self):
        seed = board("", 1)
        for w in TAPES:
            x = board(w, 1)
            self.assertEqual((x.start, x.left, x.right), (seed.start, seed.left, seed.right))
            self.assertEqual("".join(str(x[j]) for j in PINS), w.ljust(3, "0"))
            self.assertEqual([x.start+j for j, (a, b) in enumerate(zip(x.data, seed.data)) if a != b],
                             [j for j, b in zip(PINS, w) if b == "1"])

    def test_one_switch(self):
        live, halt = (replay(w, 4, right="11001") for w in ("111", "101"))
        self.assertEqual(live.alarms, ())
        self.assertEqual(halt.alarms, (209732,))
        self.assertEqual([t for t, (a, b) in enumerate(zip(live.sensor, halt.sensor)) if a != b],
                         [210058])


if __name__ == "__main__":
    unittest.main()
