from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_growth import Value
from research.bobbin.relay.bobbin_relay_rail_reset import (
    compile_prefix, observe, redirect,
)


class TestReset(TestCase):
    def test_mixed(self):
        for b in (0, 1):
            code = ["0=1+"]*4 + ["Z", "1+0=", "Z", "Z"]
            x = compile_prefix(b, code)
            h, p = observe(x, "TTTTZTZZ")
            self.assertEqual(h[4:6], [Value(4*b, b), Value(0, 1-b)])
            self.assertEqual(h[-3:], [Value(b, b), Value(0, 1-b), Value(0, 1)])
            self.assertEqual([r.value for r in p], [1-b, 1-b, 1])

    def test_recurrent(self):
        code = ["0=1+", "Z"]*4
        x = [compile_prefix(b, code) for b in (0, 1)]
        self.assertEqual(x[0] ^ x[1], 1 << 23)
        for b in (0, 1):
            h, p = observe(x[b], "TZ"*4)
            self.assertEqual([r.value for r in p], [1-b, b]*2)
            self.assertEqual([v.count for v in h[1::2]], [b, 1-b]*2)
            self.assertEqual(p[0].tick, 2**9372-468)
            for a, c in zip(p, p[1:]):
                self.assertLess(a.tick, c.tick)
                self.assertEqual(c.ray-a.ray, 4689)
                self.assertEqual(c.depth-a.depth, 469)

    def test_generated_contact(self):
        code = ["0=1+", "Z"]*3
        x = compile_prefix(1, code)
        _, p = observe(x, "TZ"*3)
        for first, last in zip(p, p[1:]):
            for bit in (0, 1):
                self.assertEqual(redirect(x, first, last, bit), 1-bit)
        with self.assertRaises(ValueError):
            redirect(x, p[0], p[2], 0)

    def test_all_tables_before_reset(self):
        for b, u, v, a, c in product("01", "01", "01", "-=+", "-=+"):
            x = compile_prefix(int(b), ["0+1+", u+a+v+c, "Z"])
            h, p = observe(x, "TTZ")
            n = "-=+".index(a if b == "0" else c)
            self.assertEqual(h[-2].count, n)
            self.assertEqual(p[0].value, int(n == 0))
            self.assertEqual(h[-1], Value(0, int(n == 0)))
