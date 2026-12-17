import unittest

from research.forward_loom.shutter import forward_loom_shutter as shutter


class LoomShutter(unittest.TestCase):
    def test_all_small_pairs(self):
        for n in range(5):
            for m in range(5):
                result = shutter.replay(n, m, 4)
                self.assertEqual(result.generation, n+1 if n < m else None)
                self.assertEqual(result.signature, "110" if n < m else "111")
                self.assertEqual(result.first_high, min(shutter.arrive(n),
                                                        shutter.close_at(m)))
                self.assertEqual(result.width, 31+42*685+1+749)

    def test_independent_halves(self):
        capacity = 5
        for i in range(capacity):
            for j in range(i+1, capacity+1):
                a = shutter.encode(capacity, i, i)
                b = shutter.encode(capacity, i, j)
                self.assertEqual(a.data[-shutter.arrive(capacity):],
                                 b.data[-shutter.arrive(capacity):])
                self.assertEqual(a.start, b.start)
                self.assertIsNone(shutter.inspect(a, capacity)[1])
                self.assertEqual(shutter.inspect(b, capacity)[1], shutter.arrive(i))

    def test_padding(self):
        for n, m in [(0, 0), (3, 1), (2, 4)]:
            small = shutter.reader(shutter.tape(n, m))
            big = shutter.encode(n+m+2, n, m)
            for j in range(big.start-137, shutter.arrive(n+m+2)+137):
                self.assertEqual(small[j], big[j])

    def test_unrestricted_eastern_wake(self):
        for n, m in [(1, 1), (2, 3), (3, 1)]:
            for wake in ("", "1"*1000, "1010100011"*80):
                result = shutter.replay(n, m, 3, wake=wake)
                self.assertEqual(result.generation, n+1 if n < m else None)
        self.assertEqual(shutter.replay(0, 1, backend="python").temporal, 203)

    def test_several_generations(self):
        positive = shutter.replay(5, 6, 6)
        negative = shutter.replay(6, 6, 6)
        self.assertEqual(positive.spatial, 886)
        self.assertIsNone(negative.temporal)

    def test_invalid_levels(self):
        for args in [(0, 0, 1), (2, 3, 1), (1, -1, 1), (0, 0, -1)]:
            with self.assertRaises(ValueError):
                shutter.encode(*args)
