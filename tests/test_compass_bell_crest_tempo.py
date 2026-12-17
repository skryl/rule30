import unittest

from research.compass_bell.crest_five import compass_bell_crest_five as five
from research.compass_bell.crest_tempo import compass_bell_crest_tempo as t
from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.general.orbits.orbits import EXE


class TempoTest(unittest.TestCase):
    def test_stock(self):
        p = five.stamp(0)[:12238]
        self.assertEqual(t.stock()[:12238], p[8238:]+p[:8238])
        self.assertEqual(t.stock()[-19:], five.cells(19, t.PACKET))

    def test_nor(self):
        for pair in range(4):
            for high in range(32):
                x = ((high*4+pair) << 19)+t.PACKET
                self.assertEqual(five.tick13(x) & 1, int(pair == 0))

    def test_transitions(self):
        for cycle in t.CYCLES:
            for a, b in zip(cycle, cycle[1:]+cycle[:1]):
                for high in range(128):
                    x = ((high*1024+a) << 19)+t.PACKET
                    self.assertEqual(five.tick13(x) % 1024, b)
        self.assertEqual(t.CYCLES[0][0] ^ t.CYCLES[1][0], 1 << 8)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "needs fast orbit and stripe tools")
    def test_nand(self):
        slots = five.formula((0, 1))
        for w in ("00", "01", "10", "11"):
            r = t.replay(five.issue(slots, w), 20000)
            self.assertEqual(r.delay, 39 if w == "11" else 52)
            self.assertEqual(r.pulses, 1+20000//r.delay)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "needs fast orbit and stripe tools")
    def test_switch(self):
        for op in ("00000", "00101"):
            for n in (0, 181, 375):
                r = t.replay(op, 20000, switch=n)
                self.assertEqual(r.switched, n*r.delay)
                self.assertEqual(r.pulses, n+1+(20000-r.switched)//(91-r.delay))
