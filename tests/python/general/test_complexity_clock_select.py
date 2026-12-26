from itertools import product
from os import environ
from unittest import TestCase, skipUnless

from research.general.complexity.clock_select import block, board, loops, pad, replay, schedule
from research.general.lamp_stop.carrier29_rim_duet_checker import date
from research.general.orbits.orbits import EXE


class ClockSelectTest(TestCase):
    def test_alignment(self):
        for n in (0, 1, 13, 14, 15, 1037, 1038, 1039, 2048):
            w = "0"*n
            self.assertLessEqual(6, len(pad(w))-n)
            self.assertLessEqual(len(pad(w))-n, 1029)
            self.assertEqual(len(pad(w)), 20+1024*block(n))
            t = 8192*loops(n)+425
            self.assertEqual(date(pad(w)), t)
            for k in {1, 2, 3, n}:
                if 0 < k <= n:
                    self.assertGreaterEqual(date(pad("1"*k+w[k:])), t+52)
        with self.assertRaises(ValueError):
            pad("02")
        with self.assertRaises(ValueError):
            block(-1)

    def test_schedule(self):
        ws = list(schedule(14))
        self.assertEqual(len(ws), 488)
        self.assertEqual(ws, sorted(ws))
        self.assertEqual(ws[-3], (1982912, 1980860, 5))
        self.assertEqual(ws[-1], (1982914, 1980862, 1))
        self.assertEqual(list(schedule(0)), ws)

    def test_literal_slots(self):
        x = board("00", 0, 1, 0, 0, 1)
        y = board("01", 0, 1, 0, 0, 1)
        self.assertEqual((x.start, x.left, len(x.right)), (-2054, "0", 35))
        self.assertEqual(x.right, y.right)
        self.assertEqual(len(x.data), len(y.data))
        # The only varying block is one 715-site slot at index 7 from the east.
        lo = -1+715*(203*20-8)-x.start
        self.assertEqual(x.data[:lo], y.data[:lo])
        self.assertNotEqual(x.data[lo:lo+715], y.data[lo:lo+715])
        self.assertEqual(x.data[lo+715:], y.data[lo+715:])
        with self.assertRaises(ValueError):
            board("00", 0, 2, 0, 0, 1)

    @skipUnless(EXE.is_file() and environ.get("RULE30_CLOCK_SELECT_WIDE") == "1",
                "set RULE30_CLOCK_SELECT_WIDE=1 for two-million-tick replays")
    def test_execute(self):
        for w, a, b, e in product(("0"*14, "1"+"0"*13), range(2), range(2), range(2)):
            engine, count, raw = replay(w, 0, 1, a, b, 1-e)
            self.assertIn(engine, ("avx2", "avx512"))
            self.assertEqual(count, 488)
            self.assertEqual(int(raw[-1]), e ^ (a if "1" not in w else (a & b)))
