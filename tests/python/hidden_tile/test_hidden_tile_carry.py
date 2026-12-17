from itertools import product
import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.carry.hidden_tile_carry import columns, install, queries, replay


class CarryTest(unittest.TestCase):
    def test_all_short_words(self):
        for n in range(14):
            shape = [k for _, k in columns("0" * n)]
            for bits in product("01", repeat=n):
                word = "".join(bits)
                jobs = columns(word)
                self.assertEqual([k for _, k in jobs], shape)
                self.assertTrue(all(2 * k == len(w) <= 4 for w, k in jobs))
                self.assertEqual(all(w.count("1") == k for w, k in jobs),
                                 2 * word.count("1") == n)

    def test_redundant_digits(self):
        self.assertEqual(queries(["10", "000111"]), [("1100", 2), ("01", 1), ("01", 1)])
        self.assertNotEqual(columns("000011"), columns("100001"))
        self.assertEqual(queries([]), [("", 0)])

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_several_columns(self):
        for word, hit in (("000111", False), ("000001", True)):
            _, result = replay(["", word])
            self.assertEqual(result.first is not None, hit)
            self.assertEqual(len(result.restarts), 2)
            self.assertLessEqual(result.patch_size, 114714 + 535552 * len(word))

    def test_invalid(self):
        for fields in (["2"], ["", "abc"]):
            with self.assertRaises(ValueError):
                install(fields)
