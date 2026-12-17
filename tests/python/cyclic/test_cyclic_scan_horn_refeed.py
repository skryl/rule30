import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.cyclic.scan_horn_refeed.cyclic_scan_horn_refeed import ANCHOR, PERIOD, TICKS, dates, model, replay, steps
from research.general.orbits.orbits import EXE


class RefeedTests(unittest.TestCase):
    def test_exact_source_rewrites(self):
        for p, q in product(range(5), range(4)):
            first, second = steps(p, q)
            late = dates(p, q)[1]
            self.assertEqual(first, 9)
            for a, u, v in product("01", repeat=3):
                heads = model(p, q, a+u+v, late+4)
                self.assertEqual(heads[1], "0"+a+str(1-int(a))+"0")
                self.assertEqual(heads[2:second//4], ("0010",)*(p+q+1))
                self.assertEqual(heads[second//4], u+"000")
                self.assertEqual(heads[second//4+1:late], ("0000",)*(p+q+1))
                cycle = ("0100", "1000")*3 if v == "1" else ("",)*6
                self.assertEqual(heads[late:], cycle[:5])

    def test_invalid(self):
        for word in ("", "00", "x", "0000"):
            with self.assertRaises(ValueError):
                replay(1, 2, word)
        with self.assertRaises(ValueError):
            replay(-1, 2, "101")
        with self.assertRaises(ValueError):
            replay(1, 2, "010", cycles=-1)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_two_independent_edits(self):
        # All four combinations on the same physical input. Also check
        # a double intervention in the opposite direction.
        traces = {s: replay(0, 0, s, right="10110") for s in ("1", "100", "101", "110", "010")}
        self.assertEqual(traces["1"].flips, ())
        self.assertEqual(traces["100"].flips, ((9*PERIOD, 7),))
        self.assertEqual(traces["110"].flips, ((13*PERIOD, 7),))
        for s in ("101", "010"):
            self.assertEqual(traces[s].flips, ((9*PERIOD, 7), (13*PERIOD, 7)))
        self.assertEqual(traces["101"].heads[3], "0000")
        self.assertEqual(traces["110"].heads[3], "1000")
        for s, trace in traces.items():
            if s[-1] == "1":
                self.assertEqual(trace.column, traces["1"].column)
                self.assertEqual(trace.alarms, ())
                self.assertEqual(trace.heads[5:], ("0100", "1000"))
            else:
                self.assertEqual(trace.column, traces["100"].column)
                self.assertEqual(trace.alarms, (5*TICKS+ANCHOR, 6*TICKS+ANCHOR))
                self.assertEqual(trace.heads[5:], ("", ""))
