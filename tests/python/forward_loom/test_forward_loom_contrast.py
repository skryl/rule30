import unittest

from research.forward_loom.contrast.forward_loom_contrast import contrast, residue


class ContrastTest(unittest.TestCase):
    def test_labels(self):
        # The length and operand proofs work for arbitrary biases.
        for bias in (lambda n: n//3, lambda n: 17+(1 << (5*n))):
            seen = {}
            for s in range(55):
                n = 14*(s+4)
                values = [residue(n, bias(n), m, b, 3*(n+3))
                          for m in range(s+1) for b in (0, 1)]
                self.assertEqual(len(set(values)), len(values))
                for k, prior in seen.items():
                    self.assertTrue(prior.isdisjoint(x % (1 << k) for x in values))
                seen[n+2] = {x % (1 << (n+2)) for x in values}

    def test_raw_and_physical(self):
        for j in (0, 3, 6):
            first, second = contrast(j)
            self.assertIn(first, (68, 354))
            self.assertIsNone(second)
