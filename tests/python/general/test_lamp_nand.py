"""Check both stationary reports, their common causal path and the stored ranks."""
import unittest

from research.general.lamp_nand import lamp_nand as nand
from research.quick.activity import quick_activity as activity


class LampNand(unittest.TestCase):
    def test_all_ticks(self):
        for x in (0, 3, 7, 11, 19, 27, activity.LATE, 0xFEDCBA9876543213):
            with self.subTest(word=x):
                events = nand.replay(x, 320, backend="python")
                for b in (0, 1):
                    lag = 0 if b else 7
                    gap = 8*(nand.BOUND[b]+1)
                    ticks = [8*i+lag for i, value in events if value == b]
                    self.assertLess(ticks[0], gap)
                    self.assertLessEqual(8*320-ticks[-1], gap)
                    self.assertTrue(all(r-l <= gap for l, r in zip(ticks, ticks[1:])))
                _, independent = activity.replay(x, 320)
                self.assertEqual(events, [(i, e.data) for i, e in enumerate(independent)
                                          if e.transfer])

    def test_changing_data(self):
        events = nand.replay(19, 320)
        self.assertEqual(events[:5], [(0, 0), (2, 1), (4, 1), (5, 0), (8, 1)])
        for bit in (0, 1):
            i = next(i for i, v in events if i > 170 and v == bit)
            self.assertEqual(nand.comparison(19, i, 2), 1-bit)
            if not bit:
                self.assertEqual(nand.comparison(19, i, 4), 1)

    def test_diagnostic_scope(self):
        self.assertEqual(nand.comparison(19, 0, 4, "python"), 1)
        self.assertEqual(nand.comparison(11, 0, 2, "python"), 0)
        with self.assertRaises(ValueError):
            nand.comparison(11, 0, 4)
        with self.assertRaises(ValueError):
            nand.comparison(3, 0, 2)
        with self.assertRaises(ValueError):
            nand.replay(1, 150)
        with self.assertRaises(ValueError):
            nand.replay(19, 0)

    def test_certificates(self):
        for bit, count in enumerate((47355, 115592)):
            trees = nand.stored(bit)
            self.assertEqual(sum(nand.verify(bit, trees)), count)
            with self.assertRaises(ValueError):
                nand.verify(1-bit, trees)
            with self.assertRaises(ValueError):
                nand.verify(bit, [trees[0], 1022, *trees[2:]])

    def test_wrong_cap(self):
        self.assertEqual(nand.parse("(.node 4 (rankTree% 0x2) (rankTree% 0x4))"), (2, 4))
        with self.assertRaises(ValueError):
            nand.parse("(.node 3 (rankTree% 0x2) (rankTree% 0x4))")
