"""Independent arithmetic and placement checks for the return frame."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag import number
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_return import (
    gate, marker, scheme,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_return_port import (
    View, compact, digit, lag, port,
)


class TestReturnPort(TestCase):
    def test_recovers_dividend(self):
        for d, g, k, a in product((2, 4, 16), (1, 2, 7), range(50), (0, 1, 2, 3, 10, 311)):
            shift = port(g, d, k, a)
            periods, residue = divmod(shift.rays, 45279*g*2*d)
            self.assertEqual(residue, 0)
            gain = g*periods*2*d
            delay, residue = divmod(shift.time-30840*gain, 15)
            self.assertEqual(residue, 0)
            front = g*k+k//d
            self.assertEqual(front+gain-delay, g*(d*a+digit(d, k))+a)

    def test_forward_cones(self):
        for d, g, k, a in product((2, 16), (1, 3, 5), (0, 17, 100000), (0, 3, 72000)):
            t, x, _ = gate(0, g, d, k)
            u, y, _ = marker(0, g, d, k, a)
            v, z, _ = port(g, d, k, a).window(gate(0, g, d, 0))
            self.assertLess(abs(y-x), u-t)
            self.assertLess(abs(z-y), v-u)

    def test_digit_and_code(self):
        rules = ("11", "0", "", "001")
        m = len(rules)
        d = 2*m
        for length in range(4):
            spec = scheme(rules, length)
            for letters, b, r in product(product("01", repeat=length), "01", range(m)):
                y = "".join(letters) + (rules[r] if b == "1" else "")
                if not y:
                    continue
                k = d*number(y)+m*int(b)+r
                j = (r+1) % m
                v = y[1:] + (rules[j] if y[0] == "1" else "")
                self.assertEqual(digit(d, k), j+m*int(y[0]))
                self.assertEqual(k//d+spec.slots[k % (2*d)]+1, 2*(number(v)+1))

    def test_replay_geometry(self):
        x = compact()
        self.assertEqual((x.start, x.right, len(x.left)), (408, "0", 362232))
        view = port(2, 2, 4, 1)
        self.assertEqual(view, View(2715315, 3984552))
        self.assertEqual(view.window(gate(0, 2, 2, 2)), (2838810, -1326450, 1))
        t, x, w = marker(0, 2, 2, 4, 1)
        self.assertEqual(lag((t, x, w), 2), (t+30480, x-14232, 1))

    def test_bounds(self):
        for g, d, k, a in ((0, 2, 0, 0), (1, 3, 1, 1), (2, 2, -1, 0), (1, 4, 1, -1)):
            with self.assertRaises(ValueError):
                port(g, d, k, a)


if __name__ == "__main__":
    main()
