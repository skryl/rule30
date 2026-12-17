import unittest

from research.coupler.dual.coupler_dual import TARGET, advance
from research.coupler.words.coupler_words import ENDINGS, language, physical, unrestricted


class WordTests(unittest.TestCase):
    def test_endings(self):
        for i, row in enumerate(ENDINGS):
            self.assertEqual(set(row.split()),
                             {advance(str(i)+a+b) for a in "012" for b in "012"})

    def test_physical(self):
        for n, count in enumerate((3, 8, 20, 50, 124, 302, 729, 1741), 1):
            words = language(n)
            self.assertEqual(len(words), count)
            self.assertEqual(words, physical(n))
            self.assertIn(TARGET[:n], words)

    def test_preimages(self):
        for n in range(4, 8):
            words = language(n)
            self.assertEqual(words, unrestricted(n, n-3))
            self.assertTrue(words < unrestricted(n, n-4))
        self.assertEqual(unrestricted(5, 1)-language(5), {"10001", "10022"})
