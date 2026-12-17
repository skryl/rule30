import unittest

from research.forward_loom.weave.forward_loom_weave import install, replay


class WeaveTest(unittest.TestCase):
    def test_independent_pin(self):
        for word in ("", "0", "1-", "1-00"):
            x, width, _ = install(word, 0)
            y, _, _ = install(word, 1)
            self.assertEqual(x ^ y, 1 << (width + 957))
            z, _, _ = install(word, 0, 31)
            self.assertEqual(x ^ z, 31 << (width + 958))

    def test_recurrence(self):
        for word, score in (("", 0), ("0", 1), ("1-00", 0), ("01-1", 2)):
            for bit in (0, 1):
                _, _, actual = replay(word, bit, 0xD1C3)
                total = len(word) - word.count("-")
                self.assertEqual(actual, total - score if bit else score)
