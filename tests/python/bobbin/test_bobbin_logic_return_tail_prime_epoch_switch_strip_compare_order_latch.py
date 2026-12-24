"""The terminal comparison selects repeated writes on a second, independent bit."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_latch as latch


class StripCompareOrderLatchTest(TestCase):
    def test_independent_inputs(self):
        for a, b, c, d, s in product((1, 2), (1, 2), (1, 2), (1, 2), (0, 1)):
            cs = latch.tests(a, b, c, d)
            _, _, _, visits, _ = latch.record(cs, 0, s, 12, 18)
            q = int(a <= b and d < c)
            self.assertEqual(visits[0], (q, s))
            self.assertEqual(visits[1], (1-q, q ^ s))
            self.assertEqual(visits[:9], visits[4:])
            self.assertEqual(len(set(visits)), 4)

    def test_repeated_deep_writes(self):
        for a, b in ((3, 1), (1, 3)):
            for s in (0, 1):
                cs = latch.tests(a, b, 2, 1)
                _, n, r, v, trace = latch.record(cs, 0, s, 240, 512)
                self.assertEqual((n, r), (237, 22))
                self.assertEqual(v[:4], v[236:240])
                entries = latch.wake.repeated(trace, (4, 8, 16))
                self.assertTrue(any(k[2] > 200 for k in entries))

    def test_scalar_and_exteriors(self):
        for s in (0, 1):
            x, y = (latch.layout((), q, s) for q in (0, 1))
            self.assertEqual((x.left, x.right), (latch.order.WALL, "0"))
            self.assertEqual([i for i in range(x.start, 3) if x[i] != y[i]], [1])
            fast = latch.record((), 1, s, 8, 32)
            slow = latch.record((), 1, s, 8, 32, "python")
            self.assertEqual(fast[1:], slow[1:])
            self.assertEqual(x, latch.layout((), 0, s, "python"))
