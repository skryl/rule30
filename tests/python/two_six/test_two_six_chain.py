import itertools
import unittest

from research.two_six.chain import two_six_chain as chain
from research.two_ray.overview.two_ray import EXAMPLE, State
from research.two_six.overview.two_six import initial, step, sweep


class ChainTest(unittest.TestCase):
    def test_guarded_truth_table(self):
        for yes, no, select in itertools.product(range(2), repeat=3):
            for top in range(8):
                w = chain.word(yes, no)
                self.assertEqual(w >> 1 & 1, yes)
                self.assertEqual(w >> 3 & 1, no)
                w |= (select | 2 | top << 2) << 16
                for _ in range(8):
                    w = chain.frame(w)
                self.assertEqual(w & 3, select | 2)
                self.assertEqual(w >> 4 & 1, yes if select else no)

    def test_all_positions(self):
        pairs = ((0, 0), (1, 0), (0, 1), (1, 1))*22
        for a, b in ((0, 0), (1, 0), (0, 1)):
            bits = chain.seed(pairs, a, b)
            for flip in [None, 0, 1, 7, 19, 87]:
                out = tuple(chain.stream(bits, len(pairs), flip))
                self.assertEqual(out, tuple(pair[(a or b) ^ int(flip is not None and flip <= i)]
                                            for i, pair in enumerate(pairs)))

    def test_one_decision(self):
        for op, mode in [("decX", "half"), ("decY", "third")]:
            table = ((op, 1, 0), ("halt",))
            for x, y in itertools.product(range(3), repeat=2):
                record = initial(table, State(0, x, y))
                positive = bool(x if op == "decX" else y)
                a = chain.cycle(table, record)
                b = chain.cycle(table, record, True)
                self.assertEqual(a[1:], step(table, record))
                self.assertEqual(a.halt, positive)
                self.assertEqual(b.halt, not positive)
                self.assertEqual(b.pc, int(not positive))
                self.assertEqual(b.digits, sweep("stay" if positive else mode, record[1]))

    def test_every_step(self):
        for table in [EXAMPLE, (("incX", 1), ("incY", 0)), (("halt",),)]:
            for x, y in [(0, 0), (1, 2), (2, 1)]:
                record = initial(table, State(0, x, y))
                for _ in range(8):
                    result = chain.cycle(table, record)
                    self.assertEqual(result[1:], step(table, record))
                    self.assertEqual(result.halt, table[result.pc][0] == "halt")
                    record = result[1:]

    def test_scalar_stationary(self):
        for y in (0, 1):
            table = (("decY", 1, 0), ("halt",))
            record = initial(table, State(0, 0, y))
            bits, count = chain.install(table, record)
            lo = 11-16*count
            live = {lo+j for j in range(16*count+4) if bits >> j & 1}
            visits = []
            for t in range(1, 8*count+2):
                live = {j for j in range(min(live)-1, max(live)+2)
                        if (j-1 in live) ^ (j in live or j+1 in live)}
                if t == 1:
                    self.assertEqual(12 in live, bool(y))
                if t == 17:
                    self.assertEqual(0 in live, bool(y))
                if t >= 9 and t % 8 == 1:
                    visits.append(int(17-t in live))
            self.assertEqual(visits, list(chain.stream(bits, count)))

    def test_early_sample_not_safe(self):
        table = (("decY", 1, 0), ("halt",))
        bits, count = chain.install(table, initial(table, State(0, 0, 0)))
        samples = []
        for t in range(18):
            samples.append(bits >> (16*count-11-t) & 1)
            bits = chain.frame(bits)
        self.assertTrue(any(samples[:-1]))
        self.assertFalse(samples[-1])
