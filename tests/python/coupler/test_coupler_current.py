import unittest

from research.coupler.current.coupler_current import crossing, hear, hops


class CurrentTests(unittest.TestCase):
    def test_phase(self):
        for d in range(200, 629):
            k = hops(d)
            r = 39*k-d
            self.assertTrue(3 <= r <= 80)
            self.assertNotEqual(r%11, 2)
            self.assertGreaterEqual(d-13*k, d//4+11)

    def test_columns(self):
        for d in (200, 203, 231, 232, 233, 234, 242, 254, 304, 357, 501, 701, 1700):
            k = hops(d)
            for fault in (False, True):
                x = crossing(d, fault, "1001", "011101")
                self.assertEqual(x.change, d-13*k if fault else 26*k-2)
                self.assertTrue(all(hear(x.column, a) != fault for a in range(d//4+1)))
                if not fault:
                    self.assertEqual(x.first, 26*k)

    def test_flanks(self):
        for d in (200, 208, 221, 311, 377):
            for fault in (False, True):
                for west, east in (("1", ""), ("10", "00100"), ("1011", "111111")):
                    x = crossing(d, fault, east, west)
                    self.assertEqual(hear(x.column), not fault)
