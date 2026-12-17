import unittest
from itertools import product

from research.forward_loom.duel.forward_loom_duel import schedule
from research.forward_loom.weights.forward_loom_weights import contact, weights


class WeightTest(unittest.TestCase):
    def test_larger_schedules(self):
        for m, n, b in product((0, 1, 2, 7, 23, 71), (0, 1, 3, 12, 47), range(2)):
            s = schedule(m, n, b)
            self.assertEqual(contact(s.word), s.contact)

    def test_independent_terms(self):
        for k in (1, 2, 6, 18):
            seen = set()
            for m in range(k+1):
                a, b = (weights(schedule(m, k-m, v).word) for v in range(2))
                self.assertEqual(a[:2], b[:2])
                if m == 0:
                    basis = a[0], a[2], b[2]
                self.assertEqual((a[0], a[2], b[2]), basis)
                seen.update((sum(a), sum(b)))
            self.assertEqual(len(seen), 2*(k+1))

    def test_invalid(self):
        for w in ("", "0"*56, "0"*55+"x"):
            with self.assertRaises(ValueError):
                contact(w)
