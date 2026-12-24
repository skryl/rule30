from unittest import TestCase, skipUnless

from research.coupler.stripe_bank.coupler_stripe_bank_window import (
    PAIRS, bank, controlled, initial, paired,
)
from research.general.orbits.orbits import EXE


class WindowTest(TestCase):
    def test_literal(self):
        rows = [initial(a, b, pins=True) for a, b in PAIRS]
        for (a, b), row in zip(PAIRS, rows, strict=True):
            self.assertEqual((row.start, len(row.data), row.left, row.right), (1, 119, bank.WEST, "0"))
            self.assertEqual((row[30], row[118], row[119]), (a, b, 1))
            self.assertEqual(row.data[:29], rows[0].data[:29])
            self.assertEqual(row.data[30:117], rows[0].data[30:117])
        self.assertEqual(len({initial(a, b).data[:29] for a, b in PAIRS}), 1)

    def test_aligned(self):
        name, signs = paired(299, "python")
        self.assertEqual(name, "python")
        self.assertEqual(signs, "1011"*64)

    def test_decision(self):
        _, values = controlled(160, "python")
        for q, r in PAIRS:
            pair = values[q, r]
            self.assertEqual(pair[45][2:], (q & (1-r), 1-r))
            self.assertEqual(pair[44][1:3], (1-q, r ^ (1-q)))

    @skipUnless(EXE.is_file(), "make orbit_fast for independent native replay")
    def test_native(self):
        self.assertEqual(paired(4139)[1], "1011"*1024)
        _, values = controlled(4096)
        _, short = controlled(400, "python")
        for key in PAIRS:
            self.assertEqual(values[key][:401], short[key])

    def test_errors(self):
        with self.assertRaises(ValueError):
            paired(43)
        with self.assertRaises(ValueError):
            controlled(44)
        with self.assertRaises(ValueError):
            initial(-1, 1)
