"""Direct replay, prefix consistency and a one-site causal test."""

from itertools import product
import os
from random import Random
from tempfile import TemporaryDirectory
import unittest

from research.general.clock_pipeline.clock_pipeline import build, example, packed, Stage
from research.general.clock_recurrence.clock_recurrence import prefix, toggle
from research.general.clock_selector.clock_selector import step


class RecurrenceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = TemporaryDirectory()
        cls.exe = build(cls.tmp.name)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_literal(self):
        for n in (0, 1, 2):
            trace = prefix(self.exe, [toggle()]*n)
            self.assertEqual(trace.row(0) ^ trace.row(1), 1 << (28277*n))
            self.assertEqual(trace.row(1).bit_length(), 28277*n+1)
            for s in (0, 1):
                self.assertEqual(trace.replay(self.exe, s),
                                 tuple(s ^ (k % 2) for k in range(n+1)))

    def test_different_future(self):
        a = prefix(self.exe, [toggle()])
        b = prefix(self.exe, [toggle(), example()[0]])
        for s in (0, 1):
            self.assertEqual(a.row(s), b.row(s) >> 28277)
            self.assertEqual(b.replay(self.exe, s), (s, 1-s, 1-s))
            self.assertEqual(b.replay(self.exe, s, 1), (s, s, s))

    def test_shifted_coordinate(self):
        # Rule 30 in ordinary coordinates, updating one cell at a time.
        x = 0x2a50c55
        observations = ((0, 19), (3, 15), (11, 5), (14, 0))
        row = {i for i in range(30) if x >> i & 1}
        expected = []
        for t in range(15):
            for at, k in observations:
                if t == at:
                    expected.append(sum(1 << r for r in range(4) if k+t+r in row))
            row = {i for i in range(-16, 50)
                   if ((i-1 in row) ^ (i in row or i+1 in row))}
        self.assertEqual(packed(self.exe, x, 14, observations), (tuple(expected), ()))

    def test_cross_rows(self):
        rng = Random(300)
        for width in (1, 62, 64, 245):
            x = rng.getrandbits(width)
            pos = ((0, width), (4, width//2), (12, 0), (297, 0))
            for change in (None, 1, 2):
                expected = []
                row = x
                for t in range(298):
                    for i, (at, k) in enumerate(pos):
                        if at == t:
                            if change == i:
                                row ^= 1 << k
                            expected.append(row >> k & 15)
                    row = step(row)
                self.assertEqual(packed(self.exe, x, 297, pos, change), (tuple(expected), ()))

    def test_constant_flag(self):
        for selected, fixed, bound, answer in [("", "", 0, 1), ("", "0", 0, 0)]:
            trace = prefix(self.exe, [Stage(selected, fixed, bound)]*2)
            for s in (0, 1):
                self.assertEqual(trace.replay(self.exe, s, 1), (s, 1-answer, answer))

    @unittest.skipUnless(os.getenv("CLOCK_RECURRENCE_FULL"), "long alternating run")
    def test_arbitrary_intervention(self):
        a = prefix(self.exe, [toggle()]*3)
        b = prefix(self.exe, [toggle()]*6)
        self.assertEqual(a.cold, b.cold >> (3*28277))
        self.assertEqual(b.coordinates(), tuple((21744*k, -6533*k) for k in range(7)))
        for s, edit in product((0, 1), (None, 0, 1, 3, 5, 6)):
            self.assertEqual(b.replay(self.exe, s, edit),
                             tuple(s ^ (k % 2) ^ int(edit is not None and k >= edit)
                                   for k in range(7)))


if __name__ == "__main__":
    unittest.main()
