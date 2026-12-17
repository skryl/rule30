from itertools import product
from unittest import TestCase

from research.copper_guard.bobbin.copper_guard_bobbin import SOURCE, replay


class TestGuardBobbin(TestCase):
    def test_two_sweeps_and_common_date(self):
        self.assertEqual(len("".join(SOURCE.rules)), 21)
        for h, a in ((1, 0), (3, 0), (3, 1), (3, 2)):
            for m in range(5):
                rows = [replay("".join(w), h, a) for w in product("01", repeat=m)]
                self.assertEqual(len({r.contact for r in rows}), 1)
                self.assertEqual(rows[0].records, 5*(h+6*m+3)+3)
                self.assertIsNotNone(rows[0].stop)
                for r in rows[1:]:
                    self.assertIsNone(r.stop)
                    self.assertLess(r.renewal, r.contact)
                    self.assertLess(r.contact, r.launch)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("10x")
        with self.assertRaises(ValueError):
            replay("01", 3, 3)
