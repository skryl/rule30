"""Generated-head calendars, admissible donors and exact Rule 30 reports."""
import unittest

from research.compass_bell.crest_swap import compass_bell_crest_swap as s
from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.general.orbits.orbits import EXE


class SwapTest(unittest.TestCase):
    def test_calendar(self):
        for h in range(1, 6):
            cols = 2**h-1
            q = tuple(s.cells(h, 0, cols))
            for m in range(2**h):
                self.assertEqual(tuple(s.cells(h, m, cols-m)), q)
            for j, t, _ in q[:-1]:
                self.assertEqual(t, (13*j+195)//3)

    def test_common_suffix(self):
        for h in range(2, 6):
            for i in range(1, h):
                base = 2**h-2**i
                x = tuple(s.cells(h, base, base+1))
                y = tuple(s.cells(h, base+1, base))
                self.assertEqual(x[i:], y[i:])
                self.assertEqual(s.source(h, base, base+1)[i:], "1"*(h+1-i))
                self.assertEqual(s.source(h, base+1, base)[i:], "0"*(h+1-i))

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "needs compiled exact orbit tools")
    def test_physical(self):
        for n in (0, 1):
            p = s.replay(0, 0, n)
            self.assertEqual(p.deadline, 11446)
            self.assertEqual(p.report, 11446 if n else None)
            self.assertEqual(p.baseline, str(n))
