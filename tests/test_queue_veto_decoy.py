from itertools import product
from unittest import TestCase

from research.queue_veto.decoy.queue_veto_decoy import compare, veto


class Decoy(TestCase):
    def test_slots(self):
        self.assertEqual(compare(""), compare("0"))
        for n in range(7):
            first, second, _ = compare("0"*(n+1))
            for suffix in product("01", repeat=n):
                label = "1"+"".join(suffix)
                t, r, active = compare(label)
                self.assertEqual((t, r), (first, second))
                self.assertEqual(active > r, label.count("1") % 2 == 1)

    def test_flip(self):
        self.assertEqual(veto("001")[1:], (None, 8261))
        self.assertEqual(veto("0101")[1:], (10471, None))
        self.assertEqual(veto("010")[1:], veto("010", "python")[1:])
