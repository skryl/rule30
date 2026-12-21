import unittest

from research.bobbin.relay import bobbin_relay_rail_twenty_three_crystal_digit as digit


class CrystalDigitTest(unittest.TestCase):
    def test_all_gates_and_residues(self):
        for m in (*range(8), 12, 37, 118):
            for which in (0, 1):
                t, x, _ = digit.probe(m, which)
                lhs = (m >> 2) & 1
                rhs = (m >> which) & 1
                for table in range(16):
                    with self.subTest(m=m, which=which, table=table):
                        self.assertEqual(digit.seed(m, which, table).start, x-t)
                        _, actual = digit.observe(m, which, table)
                        truth = int(f"{table:04b}"[2*lhs + rhs])
                        self.assertEqual(truth, digit.answer(m, which, table))
                        self.assertEqual(truth, actual)

    def test_repeated_receiver(self):
        for m in (*range(8), 12, 37, 118):
            for which in (0, 1):
                _, taps = digit.chain(m, which, 12)
                self.assertEqual(str(1 - ((m >> which) & 1))*13, taps)

    def test_single_site_majority(self):
        for m in (*range(8), 12, 37):
            for which in (0, 1):
                low = digit.seed(m, which, 7).data
                high = digit.seed(m, which, 1).data
                self.assertEqual(low[1], "0")
                self.assertEqual(high, low[:1] + "1" + low[2:])
                for a in (0, 1):
                    _, val = digit.observe(m, which, 1 if a else 7)
                    total = ((m >> 2) & 1) + ((m >> which) & 1) + (1-a)
                    self.assertEqual(val, int(total >= 2))

    def test_domain(self):
        with self.assertRaises(ValueError):
            digit.seed(-1, 1, 0)
        with self.assertRaises(ValueError):
            digit.seed(1, 2, 0)
        with self.assertRaises(ValueError):
            digit.seed(1, 1, 16)


if __name__ == "__main__":
    unittest.main()
