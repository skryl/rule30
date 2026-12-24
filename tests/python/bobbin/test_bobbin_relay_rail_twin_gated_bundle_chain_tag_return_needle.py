"""Geometry tests with analytic pulse trains, separate from native replay."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_return import gate, marker
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_return_needle import (
    Result, follow, plus,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_return_port import (
    View, lag, port,
)


def synthetic(g, d, q, s, gain):
    k = 2*d*q+s
    j = 2*gain+2-s//d
    a = q+gain
    if not (0 < j <= g and q >= 1):
        raise ValueError("expected a valid pulse train")
    line = {gate(0, g, d, i): int(i != k) for i in range(k+1)}
    line.update({marker(0, g, d, k, i): int(i != a) for i in range(a+1)})
    line.update({lag(marker(0, g, d, k, a), z): int(z == j) for z in range(j+1)})
    return line, Result(a == 1, port(g, d, k, a))


class TestTagNeedle(TestCase):
    def test_two_contacts(self):
        for g, d, q in product((2, 7), (2, 4, 16), (1, 2, 7, 19)):
            for s in range(2*d):
                for gain in range((g+1)//2 if s >= d else 1):
                    line, target = synthetic(g, d, q, s, gain)
                    self.assertEqual(follow(g, d, line.pop), target)
                    self.assertFalse(line)

    def test_first_empty(self):
        for g, d in product((2, 5), (2, 16)):
            for k in range(d, 2*d):
                cells = {gate(0, g, d, i): int(i != k) for i in range(k+1)}
                self.assertEqual(follow(g, d, cells.pop), Result(True, None))
                self.assertFalse(cells)

    def test_observed_example(self):
        line, target = synthetic(2, 2, 1, 0, 0)
        self.assertEqual(target, Result(True, View(2715315, 3984552)))
        self.assertEqual(follow(2, 2, line.pop), target)

    def test_nonlocal_stride(self):
        with self.assertRaises(ValueError):
            plus(View(1, 0), View(100, 201))

    def test_bad_period(self):
        with self.assertRaises(ValueError):
            follow(2, 1, None)


if __name__ == "__main__":
    main()
