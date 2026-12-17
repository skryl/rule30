import unittest

from research.coupler.afterimage.coupler_afterimage import compare


class AfterimageTests(unittest.TestCase):
    def test_histories(self):
        for data in ("", "0", "10011", "0100110011"):
            for delay in (1, 9, 26, 77):
                sites = (0, 1, 5, 39, 137)
                for i, (old, new) in zip(sites, compare(data, 11, delay, 300, sites)):
                    self.assertEqual(new.index("1"), i)
                    self.assertEqual(old, "0"*delay+new)

    def test_blank_clock(self):
        for m in (1, 2, 7, 13, 143):
            old, new = compare("011010", 5, 2*m, 512, (150,))[0]
            a = old.index("1")
            b = new.index("1")
            self.assertEqual(a % m, b % m)
            self.assertEqual(old[a:], new[b:])
