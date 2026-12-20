from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_count import scans
from research.bobbin.relay.bobbin_relay_rail_fifteen import masks
from research.bobbin.relay.bobbin_relay_rail_growth import (
    BOOT, CONDITIONAL, HEADER, MARK, PLAIN, PULSE, RETAIN,
    Value, decode, divergent, growth, install, sweep,
)


class TestGrowth(TestCase):
    def test_forward(self):
        for b in (0, 1):
            _, values = growth(b, 18)
            self.assertEqual(values, [Value(2*j, b ^ (j % 2)) for j in range(19)])
            self.assertEqual(growth(b, 3, "python")[1], values[:4])

    def test_change_one_cell(self):
        x, y = install(0), install(1)
        self.assertEqual([i for i in range(-2000, 100) if x[i] != y[i]], [-28])
        self.assertEqual(len(x.left), 630)
        self.assertEqual(x.right, "0")
        self.assertEqual(HEADER[0] ^ HEADER[1], 1 << 28)
        self.assertEqual(BOOT[0] ^ BOOT[1], 1 << 23)

    def test_two_profiles(self):
        for b in (0, 1):
            run = divergent(b, 9)
            self.assertEqual(run[0], (Value(0, b), 1))
            self.assertEqual(run[1:], [(Value((9-b)*k, b), b) for k in range(1, 10)])
            # Independent row-by-row inverse scan, instead of the vertical sweep.
            n = 37+1547
            y = scans(BOOT[b] | (RETAIN << 37), n, 121)
            self.assertEqual(y >> (n-1), b)

    def test_independent_inputs_and_intermediate_step(self):
        for b in (0, 1):
            for count in (0, 1, 2, 23, 63):
                limit = count+9
                depth = 15*(limit+1)
                # A free suffix beyond the two alternative marker trits.
                start = masks((PULSE*count+MARK+("0" if b else "2")+"020"*45)[:depth])
                first = sweep(start, CONDITIONAL, 917, depth)
                self.assertEqual(decode(first, limit), Value(count+7-b, 1-b))
                last = sweep(first, PLAIN, 630, depth)
                self.assertEqual(decode(last, limit), Value(count+9-b, b))

    def test_malformed(self):
        with self.assertRaisesRegex(ValueError, "boundary"):
            decode(masks(PULSE*2), 1)
        with self.assertRaisesRegex(ValueError, "marker"):
            decode(masks("2"*15), 0)
        for f in (growth, divergent):
            with self.assertRaises(ValueError):
                f(0, -1)
