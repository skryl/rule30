"""Generated-head calendars, admissible donors and exact Rule 30 reports."""
import unittest

from research.compass_bell.crest_train import compass_bell_crest_train as s
from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.general.orbits.orbits import EXE


class TrainTest(unittest.TestCase):
    def test_calendar(self):
        for h in range(1, 6):
            cols = 2**h-1
            q = tuple(s.cells(h, 0, cols))
            for m in range(2**h):
                self.assertEqual(tuple(s.cells(h, m, cols-m)), q)
            for j, t, _ in q[:-1]:
                self.assertEqual(t, (13*j+195)//3)

    def test_rate(self):
        for h in range(4):
            at = 18*s.total(h)
            for j in range(s.epoch(h)+11):
                gap = s.tick(h, j+1)-s.tick(h, j)
                if j <= at:
                    self.assertTrue(1 <= gap <= 29)
                else:
                    self.assertEqual(gap, 1020)
            self.assertGreaterEqual(s.space(h), 86*(s.total(h)+1)+80)
            self.assertEqual(s.tick(h, s.epoch(h))+1,
                             78*(s.total(h)+1)+68*s.space(h)+80)

    def test_tapes(self):
        for h in range(4):
            for m in range(2**h):
                for n in range(2**h+1):
                    w = s.seed(h, m, n)
                    self.assertEqual(s.counts(w), (h, m, n))
                    self.assertEqual(len(s.program(w)), s.total(h)+1)
                    expected = "".join(str(int(m % (2**i) < n % (2**i)))
                                       for i in range(h))+str(int(m < n))
                    self.assertEqual(s.source(h, m, n), expected)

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
            self.assertEqual(p.deadline, 51022)
            self.assertEqual(p.report, 51022 if n else None)
            self.assertEqual(p.baseline, str(n))
