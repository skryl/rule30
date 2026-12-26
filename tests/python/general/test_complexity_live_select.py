from itertools import product
from os import environ
from unittest import TestCase, skipUnless

from research.general.complexity.live_select import Panel, EXAMPLE, cycles, pad, replay
from research.general.lamp_stop.carrier29_rim_duet_checker import date
from research.general.orbits.orbits import EXE


class LiveTest(TestCase):
    def test_alignment(self):
        for n in (0, 1, 21, 22, 23, 1045, 1046, 1047, 8214):
            lo = pad("0"*n)
            self.assertLessEqual(n, len(lo))
            self.assertLessEqual(len(lo), n+1023)
            self.assertEqual(date(lo), 8192*cycles(n)+1771)
            for k in {1, 2, n}:
                if 0 < k <= n:
                    self.assertGreaterEqual(date(pad("1"*k+"0"*(n-k))), date(lo)+52)
        self.assertEqual(cycles(22), 266)

    def test_every_return(self):
        for bits in product(range(2), repeat=5):
            a = Panel(*bits)
            self.assertEqual(len(a.patch()), 39)
            r = a
            keys = set()
            for i in range(8):
                keys.add((r.g, r.z))
                self.assertEqual(len(r.visit()), 6)
                r = r.step()
                if i == 3:
                    self.assertEqual(r.v, 1-a.v)
            self.assertEqual(len(keys), 4)
            self.assertEqual(r, a)
        self.assertEqual(EXAMPLE.step().step(), Panel(1, 0, 1, 0, 0))
        with self.assertRaises(ValueError):
            Panel(2, 0, 0, 0, 1).patch()

    @skipUnless(EXE.is_file() and environ.get("RULE30_LIVE_SELECT_WIDE") == "1",
                "set RULE30_LIVE_SELECT_WIDE=1 for full physical replays")
    def test_station(self):
        for b, raw in (("0", ["0000", "0"]), ("1", ["0110", "1"])):
            engine, count, r, samples = replay(b+"0"*21)
            self.assertIn(engine, ("avx512", "avx2"))
            self.assertEqual(count, 1604)
            self.assertEqual(r, EXAMPLE.step().step())
            self.assertEqual(samples, raw)
