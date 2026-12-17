import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.general.phase_memory.phase_memory import (RUN, STOP, compact_phase, digits, full_phase, padding,
                          receive, scan, trajectory)
from research.general.weighted.weighted import TRIT


class TestPhaseMemory(unittest.TestCase):
    def test_taps(self):
        self.assertEqual(RUN[:16], TRIT.states[1])
        self.assertEqual(STOP[:16], TRIT.states[0])
        self.assertEqual(digits(10), (4, 8, 9, 12, 14, 17, 18, 20, 27, 28))

    def test_wrap(self):
        for p in range(1, 6):
            for m in range(-(1 << p), (1 << p)+1):
                q = m % (1 << p)
                want = q if 2*q < (1 << p) else q-(1 << p)
                strip = compact_phase(m, p)
                self.assertEqual(scan(strip, p), want)
                self.assertEqual(strip, compact_phase(m+(1 << p), p))

    def test_inverse(self):
        for m in range(-2, 3):
            strip = full_phase(m)
            compact = compact_phase(m, 4)
            expected = (padding(len(compact))+strip)[-digits(5)[-1]:]
            self.assertEqual(compact[-digits(5)[-1]:], expected)

    def test_signed(self):
        for word, m in [("", 0), ("+", 0), ("-", 0), ("+-", 0),
                        ("+-.", -2), ("---", 2), ("+.", -1)]:
            with self.subTest(word=word, start=m):
                out = list(trajectory(word, m))
                h = word.count("+")-word.count("-")
                self.assertEqual(len(out), 36*len(word)+2+h)
                self.assertTrue(all(a["active"] for a in out[:-1]))
                self.assertEqual(out[-1]["active"], 0)
                self.assertEqual(out[-1]["value"], m+h)
                self.assertEqual(out[-1]["zero"], m+h == 0)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs the fast replay tools")
    def test_full(self):
        self.assertEqual(list(trajectory("-+", -2)), list(trajectory("-+", -2, full=True)))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs the fast replay tools")
    def test_branch(self):
        positive = list(receive("+"))
        zero = list(receive("."))
        self.assertEqual(positive[0], (232320, -131200, 1))
        self.assertEqual(zero[0], (232320, -131200, 0))
        self.assertEqual(positive[-1], (232764, -131408, 1))
        self.assertEqual(zero[-1], (232752, -131420, 0))
