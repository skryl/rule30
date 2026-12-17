"""Test exact source dates and shorter unedited multi-gate rows."""
from unittest import TestCase

from research.queue_veto.delivery.queue_veto_delivery import GATES, commands, compile_row, verify


class Delivery(TestCase):
    def test_source(self):
        for n in range(7):
            for live in (False, True):
                seq = commands(n, live)
                self.assertEqual([k for k, _, _ in seq],
                                 [21+96*j for j in range(n+1)]+[22+96*(n+1)])
                self.assertEqual([v for _, v, _ in seq],
                                 ["00"]*(n+2) if live else ["11"]*(n+1)+["10"])
                self.assertTrue(all(a[2] < b[2] for a, b in zip(seq, seq[1:])))
        self.assertEqual(commands(0, False)[-1][2].bit_length(), 242)

    def test_gates(self):
        for gap, (span, prefix, drive) in GATES.items():
            for a in (0, 1):
                for b in (0, 1):
                    for u in range(4):
                        x = prefix+(b << span)+(a << (span+gap))+(u << (span+gap+1))
                        for pair in drive:
                            self.assertEqual(x & 3, pair)
                            x ^= (x >> 1) | (x >> 2)
                        self.assertEqual(x & 1, int(not a or b))

    def test_film(self):
        for live in (False, True):
            self.assertEqual(verify((1, 2), live)[1:], (3898, 10861))
            self.assertEqual(verify((5, 24), live, "python")[1:], (4320, 12161))

    def test_joint(self):
        gaps = (1, 2, 3, 17, 32, 7)
        for live in (False, True):
            self.assertEqual(verify(gaps, live)[1:], (17794, 53501))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            commands(-1, True)
        for gaps in ([], [1], [1, 0]):
            with self.assertRaises(ValueError):
                compile_row(gaps)
