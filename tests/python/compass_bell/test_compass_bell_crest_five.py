from itertools import product
import unittest

from research.compass_bell.crest_five import compass_bell_crest_five as f
from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.general.orbits.orbits import EXE


class FiveTest(unittest.TestCase):
    def test_packets(self):
        self.assertEqual(len(f.group()), 60)
        for b, state, suffix in product(range(2), range(5), range(4)):
            x = f.PACKETS[b]+(f.WORDS5[state] << 19)+(suffix << 24)
            z = f.tick13(x)
            self.assertEqual(z % 32, f.WORDS5[f.MOVES[b][state]])

    def test_formula(self):
        slots = f.formula(((0, 1), (0, 2)))
        for w in map("".join, product("01", repeat=3)):
            ops = f.issue(slots, w)
            for state in range(5):
                v = state
                for c in ops:
                    v = f.MOVES[int(c)][v]
                self.assertEqual(v, f.MOVES[0][state] if w[0] == "1" and "1" in w[1:] else state)

    @unittest.skipUnless(EXE.is_file(), "needs fast orbit tool")
    def test_repeated(self):
        for b in range(2):
            for state in range(5):
                self.assertEqual(f.repeat(b, 1000, state).register, state)
            self.assertEqual(f.repeat(b, 2000, flip=1510).register, 1)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "needs fast orbit and stripe tools")
    def test_stationary(self):
        slots = f.formula((0, 1))
        for w in ("00", "10", "01", "11"):
            r = f.replay(f.issue(slots, w))
            self.assertEqual(r.first, None if w == "11" else 37552)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "needs fast orbit and stripe tools")
    def test_release(self):
        slots = f.formula((0, 1))
        for w in ("00", "10", "01", "11"):
            ops = f.issue(slots, w)
            r = f.release(ops, 1000)
            self.assertEqual(r.register, 2 if w == "11" else 3)
            changed = f.release(ops, 1000, flip=753)
            self.assertEqual(changed.register, 3 if w == "11" else 2)
