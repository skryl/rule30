import unittest
from collections import deque
from itertools import product

from research.watch_head_canal.bars.watch_head_canal_bars import APPEND, DOWN, U, bars, decode, first_mark, negative, plan, raw, verify
from research.watch_head_canal.octet.watch_head_canal_octet import UP


class BarsTest(unittest.TestCase):
    def test_all_flags(self):
        verify(0, 0)
        verify(0, 3)
        verify(1, 2)

    def test_exact_dates(self):
        dates = [plan(1, flags) for flags in product((0, 1), repeat=2)]
        self.assertEqual([a.command for a in dates], [3839, 3853, 3853, 3867])
        self.assertEqual([a.correction for a in dates], [55, 8712, 10109, 9856])
        self.assertEqual(len({a.point for a in dates}), 1)
        self.assertEqual(len({a.payload for a in dates}), 1)
        for x in dates:
            for y in dates:
                if x.command < y.command:
                    self.assertLess(x.contact, y.contact)
                    self.assertGreater(x.stamp, y.stamp)

    def test_issued_flags(self):
        for xs in product((0, 1), repeat=3):
            data = bars(xs)
            self.assertEqual(data[7::56], xs)
            self.assertEqual(data[35::56], xs)
            q = deque(data)
            for i in range(len(data)):
                if q.popleft():
                    q.extend(APPEND.get(i % 14, ()))
            self.assertEqual(tuple(q), tuple(bit for x in xs
                for bit in ((UP+DOWN)*2 if x else DOWN*2)))
            for i in range(len(q)):
                if q.popleft():
                    q.extend(APPEND.get(i % 14, ()))
            self.assertEqual(tuple(q), DOWN*6)

    def test_long_lived_record(self):
        flags = (0, 1)*5
        v = bars(flags)
        self.assertGreater(negative(v+raw(1, 0), len(flags)), 0)
        p = plan(1, flags)
        self.assertEqual(first_mark(v+raw(1)), (p.command, p.payload))
        self.assertEqual(decode(1, len(flags), p.stamp), flags)

    def test_dormant_and_distinct(self):
        self.assertEqual(bars((1,))[:14], U)
        self.assertEqual(bars((0,))[:14], (0,)*14)
        with self.assertRaises(ValueError):
            bars((2,))


if __name__ == "__main__":
    unittest.main()
