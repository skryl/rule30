from collections import deque
from unittest import TestCase

from research.compass.sieve.compass_sieve import BLOCK, PERIOD, TABLE, Shape, Small, factors, offset, packet, visit


class TestSieve(TestCase):
    def test_single_pops(self):
        s = Shape(0, "1")
        expected = visit(s, 0, 0)
        data = deque(s.left(0)+s.right(0))
        self.assertEqual((PERIOD, len(BLOCK)), (144, 144))
        for i in range(expected.pops):
            b = data.popleft()
            marked = b == "1" and i % PERIOD == PERIOD-1
            if marked or not data:
                self.assertEqual((i, b, marked), (expected.pops-1, "1", True))
            if b == "1":
                data.extend(TABLE.rules[i % PERIOD])
        self.assertFalse(data)

    def test_equality(self):
        s = Shape(1, "1")
        self.assertNotEqual(s.left(0), s.left(1))
        self.assertNotEqual(s.right(0), s.right(1))
        first = visit(s, 0, 0)
        self.assertEqual(first, visit(s, 1, 1))
        self.assertTrue(first.empty)
        self.assertEqual(first.pops, 7394832)
        self.assertEqual(first.amounts[-3:], ((0, 1), (2, 1), (4, 1)))

    def test_mismatch(self):
        bad = visit(Shape(1, "1"), 1, 0)
        self.assertFalse(bad.empty)
        self.assertEqual(bad.amounts[-3:], ((3, 2595), (3, 5190), (3, 10380)))

    def test_shift(self):
        for mask in ("1", "11", "101"):
            s = Shape(1, mask)
            self.assertEqual(s.compare(1, 1), 0)
            self.assertGreater(s.compare(1, 0), 0)

    def test_valuation(self):
        for n in range(1, 25):
            for c in (1, 2, 3, 6, 12, 36, 72):
                s = Shape(n, "1"*c)
                self.assertLessEqual(c*s.capacity*6, s.target)
                for d in range(1, n+1):
                    _, z = factors(s.amount(n, n-d))
                    self.assertNotEqual(z % 2 == 0, z % 3 == 0)

    def test_small_capture(self):
        r = Small()
        self.assertEqual(offset(5, [2]), 2)
        self.assertEqual((r.ray, r.capture), (-21, 8000))
        self.assertEqual(r.pulse(0), (1728, 1, 1))
        self.assertEqual(r.pulse(1), (1600, 1, 0))
        for v in (0, 1):
            self.assertEqual(r.history(v).depth, r.capture)

    def test_bad_input(self):
        with self.assertRaises(ValueError):
            Shape(1, "000")
        with self.assertRaises(ValueError):
            Shape(1, "01").amount(0, 1)
        with self.assertRaises(ValueError):
            packet(5, 6)
        with self.assertRaises(ValueError):
            factors(0)
