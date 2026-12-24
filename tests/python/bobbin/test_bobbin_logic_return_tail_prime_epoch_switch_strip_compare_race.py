"""A two-count comparison, with a later write even when its beacon lost."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_race as race


class StripCompareRaceTest(TestCase):
    def test_independent_encoding(self):
        self.assertEqual([race.code(a)[1:] for a in range(3)], [(0, 2), (13, 14), (20, 22)])
        rows = set()
        for a, b in product(range(3), repeat=2):
            u = race.layout(a, b, 0)
            v = race.layout(a, b, 1)
            mask = int(u.data, 2) ^ int(v.data, 2)
            self.assertEqual(mask, 1 << (2*race.code(b)[2]+3))
            for row in (u, v):
                self.assertEqual((row.left, row.right, row.data[-2:]), ("0", "0", "01"))
                rows.add(row)
        self.assertEqual(len(rows), 18)

    def test_first_encounter_and_later_payload(self):
        for a, b in product(range(3), repeat=2):
            left = race.replay(a, b, 0)
            right = race.replay(a, b, 1)
            self.assertEqual(left[1:3], right[1:3])
            self.assertGreaterEqual(left[1], 4*min(a, b))
            self.assertEqual(left[2], int(b < a))
            self.assertNotEqual(left[5], right[5])
            self.assertNotEqual(left[6], right[6])
            if b < a:
                self.assertEqual((left[3:5], right[3:5]), ((0, 0), (1, 1)))
            else:
                self.assertEqual(left[3:5], right[3:5])
                self.assertNotEqual(left[3], left[4])

    def test_scalar(self):
        for a, b, p in product(range(2), repeat=3):
            self.assertEqual(race.replay(a, b, p, "python")[1:], race.replay(a, b, p)[1:])
