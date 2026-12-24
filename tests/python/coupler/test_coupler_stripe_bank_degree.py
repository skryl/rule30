import unittest

from research.coupler.stripe_bank import coupler_stripe_bank_degree as degree


class DegreeTest(unittest.TestCase):
    def test_tables(self):
        _, tables = degree.replay(36)
        self.assertEqual([tables[2, d, 1] for d in range(4)], ["0011", "0110", "0101", "0010"])
        self.assertEqual([tables[n, 0, 4] for n in range(3)], ["1", "01", "0001"])

    def test_scalar_counter(self):
        for bits in degree.TRIPLES:
            x = degree.load(*bits)
            self.assertEqual(x.start, 1)
            self.assertEqual(x.left, degree.bank.WEST)
            self.assertEqual(x.right, "0")
            self.assertEqual(len(x.data), degree.TAPS[-1]+1)
            start = sum(b << j for j, b in enumerate(bits))
            # Independently shrink three ordinary, nonperiodic light cones.
            for i, site in enumerate(degree.TAPS):
                values = list(x.cone(site-32, site, 32))
                for t in range(0, 33, 4):
                    self.assertEqual(values[t][32-t], ((start+t//4) >> i) & 1)

    def test_sweep(self):
        _, python = degree.replay(32, "python")
        self.assertEqual(python, degree.replay(32)[1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            degree.load(0, 2, 1)
        with self.assertRaises(ValueError):
            degree.replay(31)
