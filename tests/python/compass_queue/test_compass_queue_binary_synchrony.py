"""Check phase alignment and the actual unedited Chime trajectory."""
import unittest

from research.general.orbits.orbits import sample, first
from research.watch_head_canal.overview.watch_head_canal import lay
from research.watch_head_canal.chime.watch_head_canal_chime import POSITIVE, FLAG
from research.watch_head_canal.needle.watch_head_canal_needle import age


def factor(h, period):
    a = period-1
    for _ in range(h+1):
        a = (a + (a % 2)*period)//2
    return 1 + (a << (h+1))


class SynchronyTests(unittest.TestCase):
    def test_odd_clocks(self):
        for period in range(1, 99, 2):
            for h in range(41):
                gain = factor(h, period)
                self.assertEqual(gain % period, 0)
                self.assertEqual(gain % (2 << h), 1)
        self.assertEqual(factor(5, 13), 65)

    def test_same_bits_early_alarm(self):
        taps = [33, 31, 30, 28, 25]
        row = lay(0, POSITIVE)
        gain = factor(5, 13)
        t0 = 2*(gain-1)*age(0, "1")
        tape = "1"
        dates = []
        for k in range(6):
            t = 2*(age(k, tape)-age(0, "1"))
            u = t0+gain*t
            self.assertEqual(u % 13, 8)
            self.assertEqual((u-t) % (2 << (k+6)), 0)
            dates.append(u)
            _, (a, b) = sample(row, [(t, t+25, 17), (u, u+25, 17)])
            self.assertEqual(a, b)
            if k == 1:
                self.assertEqual("".join(b[j-25] for j in taps[1:]), FLAG)
            tape = tape[1:]+(FLAG if k == 0 else "")
        self.assertEqual(dates[:3], [1152, 12202, 12982])
        for edit in (None, (1152, 1185)):
            self.assertEqual(first(row, "0010", 1169, site=-3, flip=edit)[1], 1169)
