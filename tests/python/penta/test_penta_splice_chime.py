from itertools import product
from unittest import TestCase

from research.penta.splice_chime.penta_splice_chime import capture, compare, sense, table, trial, verify


class SpliceChimeTests(TestCase):
    def test_policy(self):
        # Bits from west to east. A trigger occupies the five central sites.
        for v in range(1 << 14):
            j, observed = sense(v, 4)
            self.assertIn(j, (3, 4))
            self.assertEqual(observed is not None, (v >> 4) & 31 == 24)
            if v == 12679:
                self.assertEqual(observed, (1, 1))

    def test_all_instructions(self):
        for p, b, c, d in product(range(2), repeat=4):
            program = [(p, b), (1-p, c)]
            a = verify(program, d, 4)
            self.assertEqual(a, verify(program, d, 4, east="111010"*16))
            self.assertEqual(a[0][0], (13, -13, p, b | d))

    def test_unbounded_retries(self):
        for n in [0, 1, 4, 10]:
            probes = compare(n, n+4)
            self.assertEqual([c for _, _, c in probes], [0]*n+[1]*(n+4))
            self.assertEqual(probes[n][0], 195*n+143)

    def test_matching_prefix(self):
        a = [(0, 0), (0, 0), (1, 0)]
        self.assertEqual(capture(a, 0, 6), capture(trial(2), 0, 6))
        self.assertEqual(table(a), ["01", "10", "01", "10", "", "01"])
        self.assertEqual(table(a, False), ["01", "10", "01", "10", "10", "01"])
