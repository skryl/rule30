import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.queue_dial.harp.queue_dial_harp import OPS, dates, medium, replay, trace


class Harp(unittest.TestCase):
    def test_layout(self):
        self.assertEqual(len(OPS), 33)
        self.assertEqual(sum(w for w, _ in OPS), 627)
        self.assertTrue(medium(4).endswith(medium(2)))
        for n in (2, 10, 16):
            for j in range(20):
                for i, (k, m) in enumerate(dates(n, j)):
                    self.assertEqual(m, 3*k+33*n-6)
                    self.assertEqual(m, 33*(n+3*j+i))
                    self.assertGreater(m, k)

    def test_edits(self):
        self.assertEqual(trace(1, 0, 3, (0, 1))[1][-1][:4], (0, 0, 1, 0))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "large native cones")
    def test_positive_contacts(self):
        for a, b in product(range(2), repeat=2):
            _, sent, cases = replay(10, 1, a, b)
            self.assertEqual(sent, f"{b}{a}{b}")
            for (d, e), (raw, gates) in zip(((0, 0), (1, 0), (0, 1), (1, 0), (1, 1)), cases):
                u, v = b ^ d, a ^ e
                self.assertEqual(raw, f"{u}{v}{u}")
                self.assertEqual(gates, f"{u & (1-v)}{v & (1-u)}{u & (1-v)}")
