from itertools import product
import unittest

from research.compass_bell.crest_pivot_port import compass_bell_crest_pivot_port as p
from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.general.orbits.orbits import EXE, sample


class PortTest(unittest.TestCase):
    def test_mux(self):
        for s, a, b in product((0, 1), repeat=3):
            row = p.Row(p.bits(f"{a}{b}")+str(s))
            self.assertEqual((row[10], row[7], row[14]), (a, 1-b, s))
            snapshots = list(row.cone(0, 14, 7))
            self.assertEqual(snapshots[7][7], (a, b)[s])
            self.assertEqual("".join(str(z[i]+2*z[i+1]) for i, z in enumerate(snapshots[:7])),
                             "0003030")

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "needs fast orbit and stripe tools")
    def test_chain(self):
        for word in ("110", "001100110", "101100110", "01011000110"):
            r = p.replay(word, all_flips=True)
            self.assertEqual(r.interventions, 7*((len(word)-3)//2+1))
            self.assertEqual(r.first is not None, bool(int(word[1+int(r.states[-1])])))
        for s in "01":
            r = p.replay(s+"01"+"10"*7)
            self.assertEqual(r.states, (s+str(1-int(s)))*4)
            self.assertEqual(r.first is not None, s == "0")

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "needs fast orbit and stripe tools")
    def test_entry(self):
        prefix = "10111011001"
        cards = ["00", "10", "01", "11"]
        rows = [p.load(prefix+c+"0110") for c in cards]
        t = 7*((len(prefix)-3)//2)
        j = 854+87*((len(prefix)-3)//2+3)-t
        lo = rows[0].start-t
        width = j+t-lo+60
        snapshots = [sample(row, [(t, lo, width)])[1][0] for row in rows]
        for c, z in zip(cards, snapshots):
            diff = {i+lo for i, (a, b) in enumerate(zip(z, snapshots[0])) if a != b}
            self.assertEqual(diff, {j-off for bit, off in zip(c, (4, 7)) if bit == "1"})
