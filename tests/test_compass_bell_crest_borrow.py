"""Literal command walks, moving eastern tag, stationary detector."""
import unittest

from research.compass_bell.crest_borrow import compass_bell_crest_borrow as b
from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Row


class BorrowTest(unittest.TestCase):
    def test_heads(self):
        for h in range(4):
            for m in range(2**h):
                for n in range(2**h+1):
                    w = b.seed(h, m, n)
                    self.assertEqual(b.counts(w), (h, m, n))
                    commands = b.compile_tape(w)
                    self.assertEqual(len(commands), 1+(b.epoch(h)-15)//18)
                    expected = "".join(str(int(m % (2**i) < n % (2**i)))
                                       for i in range(h))+str(int(m < n))
                    self.assertEqual(b.source(h, m, n), expected)
                    for j, t, _ in list(b.route(h, m, n))[:-1]:
                        self.assertEqual(j % 18, 3)
                        self.assertEqual(commands[j//18], "P")
                        self.assertEqual(t, 830*(j//18)+782)

    def test_stream(self):
        for pattern in ("0110", "101", "0001", "110"):
            h = len(pattern)+2
            n = int(pattern[::-1], 2)
            m = (1 << len(pattern))-1-n
            self.assertEqual(b.source(h, m, n), "0"+pattern+pattern[-1]*2)

    def test_suffix(self):
        for w in ("", "0", "1", "010", "01010101"):
            x = ("1"*(len(w)+1)+"0"+w)[::-1]
            row = Row(x, 1-len(x))
            for cap in (-5, 0, 7, 130):
                tip = max(0, cap)+len(x)-1
                r = list(row.cone(cap, tip, tip))[-1]
                self.assertEqual("".join(map(str, r)), b.suffix(w, cap))

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "needs compiled exact orbit tools")
    def test_physical(self):
        for n in (0, 1):
            r = b.replay(0, 0, n)
            self.assertEqual(r.deadline, 63265)
            self.assertEqual(r.first, 63265 if n else None)
            self.assertEqual(r.heads, str(n))
