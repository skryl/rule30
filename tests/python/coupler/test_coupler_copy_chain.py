import unittest

from research.coupler.copy_chain.coupler_copy_chain import conflicts, roads


class TestCopyChain(unittest.TestCase):
    def test_conflicts(self):
        for tail in ("0", "1", "01101001", "11010"):
            with self.subTest(tail=tail):
                self.assertEqual(conflicts(tail)[1], ["1", "0", "0"])

    def test_all_roads(self):
        for links in (0, 1, 2, 5):
            for tail in ("0", "1", "01101001"):
                with self.subTest(links=links, tail=tail):
                    self.assertEqual(roads(links, 1, tail)[1], [])
                    self.assertEqual(roads(links, 0, tail)[1],
                                     [(72+129*k, links-k) for k in range(links+1)])

    def test_reference(self):
        self.assertEqual(conflicts("11", "python")[1], conflicts("11")[1])
        self.assertEqual(roads(1, 0, "0011", "python")[1], roads(1, 0, "0011")[1])
