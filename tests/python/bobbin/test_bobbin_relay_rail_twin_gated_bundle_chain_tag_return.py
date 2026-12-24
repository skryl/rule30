"""Check the slot geometry and both tag payments independently of the CA replay."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag import number
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_return import (
    compact, film, gate, marker, scheme,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_flow import block


class TestTagReturn(TestCase):
    def test_two_updates(self):
        rules = ("101", "", "0", "01", "", "11", "101", "")
        m, d = len(rules), 2*len(rules)
        for length in range(5):
            spec = scheme(rules, length)
            g = spec.size
            for letters, b, r in product(product("01", repeat=length), "01", range(m)):
                w = "".join(letters)
                raw = d*spec.scale*number(w)+m*int(b)+r
                self.assertLess(raw, spec.bound)
                q, z = divmod(raw, d)
                dividend = q + spec.gains[z]
                first = w + (rules[r] if b == "1" else "")
                t = d*number(first)+z
                self.assertEqual(dividend, g*t + t//d)
                self.assertEqual(t < 2*d, not first)
                if first:
                    phase = (r+1) % m
                    second = first[1:] + (rules[phase] if first[0] == "1" else "")
                    self.assertEqual(t//(2*d), number(first[1:]))
                    self.assertEqual(t//d + spec.slots[t % (2*d)]+1, 2*(number(second)+1))

    def test_punch_counts(self):
        for g in range(1, 10):
            for w in range(g):
                rear = earned = fuel = 0
                for i in range(2*g):
                    d = g if i == w else 0
                    fuel += d
                    if rear:
                        rear -= 1
                    else:
                        earned += 1
                        rear = d
                    if i+1 == g:
                        self.assertEqual((rear, earned, fuel), (w+1, w+1, g))
                self.assertEqual((rear, earned, fuel), (0, g, g))

    def test_period(self):
        spec = scheme(("0",), 0)
        data = film(spec)
        size = spec.size
        self.assertEqual(len(data), 45279*size*4)
        raw = []
        for w in spec.slots:
            for z in range(2*size):
                raw.append(block(size if z == w else 0, w < z <= w+size)[::-1])
        self.assertEqual(data, "".join(raw))

    def test_after_trigger(self):
        for g, d, k in product((1, 3, 5, 21), (2, 4, 16), (0, 1, 100, 1000000)):
            t, x, _ = gate(11, g, d, k)
            u, y, _ = marker(11, g, d, k, 0)
            self.assertLess(t, u)
            self.assertLess(abs(x-y), u-t)
            self.assertEqual(marker(11, g, d, k, 1), (u+30, y+30, 1))

    def test_compact_parameters(self):
        self.assertEqual(scheme(("0",), 0), ((1, 1, 2, 2), 3, 7, 28, (0, 10)))
        self.assertEqual(scheme(("1",), 0), ((1, 1, 4, 4), 5, 11, 44, (0, 27)))
        with self.assertRaises(ValueError):
            compact("10", 1)
        with self.assertRaises(ValueError):
            compact("1", 2)


if __name__ == "__main__":
    main()
