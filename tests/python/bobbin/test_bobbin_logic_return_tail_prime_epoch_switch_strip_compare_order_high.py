"""Cross-check the generated three-bit clock and the separate literal field load."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_high as high


class StripCompareOrderHighTest(TestCase):
    def test_literals(self):
        base = high.layout((0,)*5)
        for i in range(5):
            row = high.layout(tuple(int(k == i) for k in range(5)))
            self.assertEqual([k for k in range(-13, 114) if base[k] != row[k]], [109+i])
        for pins in product((0, 1), repeat=5):
            _, values = high.direct(pins)
            self.assertEqual(values[4], 4*high.gate(*pins))
            self.assertEqual(values[4:12], values[12:20])

    def test_read_back(self):
        for e in (0, 1):
            pins = 1, 1, 1, 0, e
            _, values = high.direct(pins)
            self.assertEqual(values[1] >> 2, 1-e)
            self.assertEqual(values[4] >> 2, e)
            self.assertEqual(values, high.direct(pins, backend="python")[1])

    def test_control(self):
        for a, b in ((2, 1), (1, 2), (2, 2)):
            for c, d in ((2, 1), (1, 2)):
                for s in (0, 1):
                    cells = high.latch.tests(a, b, c, d)
                    _, _, _, first, _, v = high.generated(cells, 0, s, 132)
                    self.assertLessEqual(first, 111)
                    self.assertEqual(set(v[116:124]), set(range(8)))
                    for j in range(116, 132, 4):
                        before, after = v[j] >> 2, v[j+1] >> 2
                        self.assertEqual(after, before ^ (s and a <= b and d < c))
                        self.assertEqual(v[j+4] >> 2, 1-before)

    def test_same_target(self):
        pairs = []
        for a, b in ((1, 2), (2, 1)):
            cs = high.latch.tests(a, b, 2, 1)
            _, n, r, _, _, v = high.generated(cs, 0, 1, 120)
            pairs.append((n+580, r+343, v[116:118]))
        self.assertEqual(pairs[0][:2], pairs[1][:2])
        self.assertEqual([p[-1] for p in pairs], [(7, 0), (6, 7)])
