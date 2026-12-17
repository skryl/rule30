"""Independent gate, generated-head intervention and literal input tests."""

from itertools import product
import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.pine.hidden_tile_pine import LIFT, PERIOD, STRIDE, load, replay
from research.general.orbits.orbits import EXE, sample


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "needs hidden_tile_pin and orbit_fast")
class PineTests(unittest.TestCase):
    def test_gate(self):
        for s, c, b in product((0, 1), repeat=3):
            word = f"{s}{c}{b}"
            self.assertEqual(replay(word, short=True).states, f"{s}{(s ^ c) & b}")
            if b:
                for kind in ("writer", "child"):
                    r = replay(word, veto=(0, kind), short=True)
                    self.assertEqual(r.states, f"{s}0")

    def test_propagation(self):
        self.assertEqual(replay("01111011101", short=True).states, "010011")
        word = "1" + "01"*4
        self.assertEqual(replay(word, short=True).states, "11111")
        for i in (0, 2, 3):
            for kind in ("writer", "child"):
                r = replay(word, veto=(i, kind), short=True)
                self.assertEqual(r.states, "1"*(1+i)+"0"*(4-i))

    def test_literal(self):
        j = STRIDE*2
        source = load("1010101", short=True)
        for word, t, site in (("1010001", PERIOD+LIFT, j-7157+66),
                              ("1011101", PERIOD+1, j-1)):
            other = load(word, short=True)
            lo, width = source.start-t, len(source.data)+2*t
            original, changed = [sample(r, [(t, lo, width)])[1][0] for r in (source, other)]
            self.assertEqual([lo+i for i, v in enumerate(zip(original, changed)) if v[0] != v[1]],
                             [site])


if __name__ == "__main__":
    unittest.main()
