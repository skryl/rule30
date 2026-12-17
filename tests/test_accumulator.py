import unittest
from itertools import product

from research.general.accumulator.accumulator import layout, codebook, encode, replay


class Accumulator(unittest.TestCase):
    def test_layout(self):
        self.assertEqual(layout(6), (3, 6, 7, 9, 12, 13))
        for n in range(1, 9):
            taps = layout(n)
            self.assertEqual(taps, tuple(sorted(set(taps))))
            self.assertLessEqual(taps[-1], 768 << (n-1))
            seeds, codes = codebook(n)
            self.assertEqual(len(set(seeds)), 1 << n)
            self.assertEqual(set(codes.values()), set(range(1 << n)))

    def test_independence(self):
        for bits, initial in ((1, 0), (3, 2), (4, 13)):
            prefixes = set()
            for letters in product("+.-", repeat=2):
                row, start = encode("".join(letters), bits, initial)
                self.assertEqual(start % (1 << bits), 0)
                self.assertIn(start, range(73, 73+(1 << bits)))
                prefixes.add(row.data[:-row.start+67])
            self.assertEqual(len(prefixes), 1)

    def test_transfer(self):
        for bits, initial, word in ((2, 1, ""), (1, 0, "+"), (3, 7, "++"),
                                    (4, 13, "+++"), (4, 9, "-++"), (3, 3, "+-")):
            with self.subTest(word=word, initial=initial):
                samples = list(replay(word, bits, initial, "1011"))
                h = word.count("+")-word.count("-")
                self.assertEqual([s["trit"] for s in samples], [1]*h+[0])
                self.assertEqual([s["value"] for s in samples],
                                 [(initial+k) % (1 << bits) for k in range(h+1)])

    def test_promise(self):
        with self.assertRaises(ValueError):
            list(replay("-", 3, 7))
