from research import REPO_ROOT
import re
import unittest
from itertools import product
from pathlib import Path

from research.quick.composition import quick_composition as qc


class Composition(unittest.TestCase):
    def test_programs(self):
        path = REPO_ROOT / "Rule30/QuickLabelCode.lean"
        codes = re.findall(r"=> 0x([0-9a-f]{128})", path.read_text())
        self.assertEqual(len(codes), 32)
        self.assertEqual(tuple((int(s, 16) >> (32*g)) & 0xffffffff
                               for s in codes for g in range(16)), qc.CODES)

    def test_separate_data(self):
        for use_a, g, h in product(range(2), range(16), range(16)):
            base = qc.Job(g, h, use_a, 0, 0)
            self.assertLessEqual(base.limit, 344)
            self.assertEqual(base.word & 0xff, 0x7d)
            for a, b in product(range(2), repeat=2):
                job = qc.Job(g, h, use_a, a, b)
                self.assertEqual((base.limit, base.word ^ (a << 1) ^ (b << 7)),
                                 (job.limit, job.word))

    def test_half_adder(self):
        for a, b in product(range(2), repeat=2):
            job = qc.Job(6, 2, True, a, b)
            self.assertEqual((job.limit, job.code & qc.MASK), (160, 0x25eec94))
            self.assertEqual(job.outputs(), (a ^ b, a & b))
            row = job.seed()
            self.assertEqual((row.left, row.right, row[2], row[8]), ("01", "0", a, b))
            _, hits = job.replay(extra=256)
            self.assertEqual(tuple(bit for _, bit in hits), job.outputs())
        self.assertEqual(hits, [(60, 0), (140, 1)])
        self.assertEqual(job.replay(1)[1], [(60, 0), (92, 0)])

    def test_live_operand(self):
        for g, h in [(0, 15), (7, 7), (1, 2), (5, 0), (8, 6), (14, 1)]:
            for side, a, b, v in product(range(2), repeat=4):
                job = qc.Job(g, h, side, a, b)
                _, hits = job.replay(v, extra=72)
                j = (a if side else b) + 2*v
                self.assertEqual(hits[1][1], (h >> j) & 1)

    def test_interval(self):
        expected = {72: 2214593665, 153: 1879053109, 233: 1476402267,
                    253: 2281701969, 371: 1946158169, 509: 2281701969}
        for backend in ["scalar", "auto"]:
            self.assertEqual(qc.search(backend, 8192)[1], expected)
            self.assertEqual(qc.search(backend, 594, 593)[1],
                             {k: v for k, v in expected.items() if v & qc.MASK == 593})

    def test_invalid(self):
        self.assertRaises(ValueError, qc.Job, 16, 0, True, 0, 0)
        self.assertRaises(ValueError, qc.Job, 8, 0, 3, 0, 1)
        self.assertRaises(ValueError, qc.Job(8, 0, 1, 1, 0).replay, 2)
