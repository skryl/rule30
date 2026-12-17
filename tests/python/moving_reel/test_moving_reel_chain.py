from itertools import product
from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.moving_reel.overview.moving_reel import rule
from research.moving_reel.chain.moving_reel_chain import FIELD, STOCK, command, encoded, literal_tape, replay
from research.general.orbits.orbits import EXE, sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row


class MovingReelChain(TestCase):
    def test_all_cones(self):
        for a, b, c, u, v in product(range(2), repeat=5):
            x = int(encoded(a, b, c)[::-1], 2)
            g = rule(a, b, c)
            for bits in range(4):
                y = command(u, v) | (x << 8) | (bits << 11)
                self.assertEqual(_evolve(y, 4) >> 4 & 1, g)
                self.assertEqual(_evolve(y, 5) & 7, int(encoded(g, u, v)[::-1], 2))

    def test_period(self):
        self.assertEqual(literal_tape((), "python", 34), FIELD[::-1]+STOCK)
        for a, b, c in product(range(2), repeat=3):
            row = Row(STOCK+encoded(a, b, c), -20, left=FIELD)
            _, raw = sample(row, [(5*k+4, -3*k, 1) for k in range(100)], "python")
            self.assertEqual(raw, [str(rule(a, b, c) ^ (k % 2)) for k in range(100)])

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_generated(self):
        self.assertEqual(replay("00010")[1], "10"*10)
        self.assertEqual(replay("00010", assign="111")[1], "01"*10)
