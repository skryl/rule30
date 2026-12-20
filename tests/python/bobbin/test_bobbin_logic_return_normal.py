from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_normal import (
    survey, table, tests, verify, witness,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


class NormalTests(TestCase):
    def test_all_small(self):
        self.assertEqual(survey(4), (624, 624, 5))

    def test_all_four_alternatives(self):
        u = send(0, (3, 1, 4, 3, 0)).ones
        self.assertEqual(u, (3, 3, 4, 2))
        rows = list(tests(u))
        self.assertEqual(len(rows), 16)
        for i, d, path in rows:
            self.assertNotEqual(d, u[i])
            self.assertTrue(verify(u[i:], d, path))
            self.assertFalse(verify(u[i:], u[i], path))

    def test_packed_lean_witnesses(self):
        probes, rows = table()
        self.assertEqual(len(probes), 22)
        self.assertEqual(len(rows), 4)
        for i, row in enumerate(rows, 1):
            for j in range(125):
                w = (i, j//25, (j//5) % 5, j % 5)
                self.assertTrue(verify(w, 0, probes[(row >> (8*j)) % 256]))

    def test_longer(self):
        for w in ((1, 1, 1, 1, 1, 0), (2, 1, 2, 0, 0), (1,)*100):
            path = witness(w, 0)
            self.assertTrue(verify(w, 0, path))
            self.assertFalse(verify(w, 0, path[:-1]))

    def test_invalid_or_no_certificate(self):
        self.assertIsNone(witness((0, 1), 0))
        self.assertIsNone(witness((1, 2), 0, budget=0))
        self.assertFalse(verify((1, 2), 0, ()))
        with self.assertRaises(ValueError):
            survey(-1)
