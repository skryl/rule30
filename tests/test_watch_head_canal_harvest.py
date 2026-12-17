import unittest

from research.watch_head_canal.harvest.watch_head_canal_harvest import WORDS, check, placement


class HarvestTests(unittest.TestCase):
    def test_all_switches(self):
        self.assertEqual(placement(0), 7268309)
        for word in WORDS:
            k, mark, report, lag = check(word, 0)
            if word[:2] == "11":
                b = int(word[2])
                self.assertEqual((k, mark, report, lag),
                                 (8, 939523784-128*b, 939523899-13*b, 115+115*b))
            else:
                self.assertEqual((mark, report, lag), (None, None, None))

    def test_constant_delays(self):
        for m in (14, 28):
            self.assertEqual(check("110", m)[3], 115)
            self.assertEqual(check("111", m)[3], 230)
            self.assertIsNone(check("010", m)[1])

    def test_width(self):
        self.assertEqual(check("110", 13)[3], 20)
        self.assertEqual(check("111", 13)[3], 135)
        with self.assertRaises(ValueError):
            placement(-1)
