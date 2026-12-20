import unittest
from itertools import product

from research.general.block_codes.coarse import check, exceptional, forbidden, jump


class Coarse(unittest.TestCase):
    def test_certificates(self):
        self.assertEqual(check(), {"missing": 226, "skip": 14, "rigid": 16})
        self.assertEqual(sorted(exceptional()), [
            30, 45, 75, 86, 89, 101, 106, 120,
            135, 149, 154, 166, 169, 180, 210, 225,
        ])

    def test_widest(self):
        self.assertEqual({i: w for i in range(256) if (w := forbidden(i)) and len(w) >= 9},
                         {37: '100101001', 91: '010010010', 164: '100101001', 218: '010010010'})

    def test_independent_image(self):
        for rule in range(256):
            word = forbidden(rule)
            if word is None:
                self.assertEqual(jump(rule) is None, rule in exceptional())
                continue
            for row in product(range(2), repeat=len(word)+2):
                out = ''.join(str((rule >> (4*a + 2*b + c)) & 1)
                              for a, b, c in zip(row, row[1:], row[2:]))
                self.assertNotEqual(word, out, (rule, row))

    def test_examples(self):
        self.assertEqual(jump(90), 90)
        self.assertEqual(jump(204), 204)
        self.assertIsNone(jump(30))
        self.assertIsNone(forbidden(30))
        self.assertIsNotNone(forbidden(110))
