"""Checks for a charge sign source with a single opcode."""

from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_dual import (
    expected, observe,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_dual_growth import (
    model, table,
)


class TestChargedGrowth(TestCase):
    def test_early_separation(self):
        for n in range(8):
            words = {tuple(v for _, v in model(i, n)) for i in range(1 << n)}
            self.assertEqual(len(words), 1 << n)

    def test_opposite_stock(self):
        for i in range(25):
            old, u = expected(5, table(False), i)
            new, v = expected(5, table(True), i)
            self.assertEqual(set(old), set(new))
            self.assertEqual(sum(old[p] != new[p] for p in old), 1)
            self.assertEqual((u.opcode, v.opcode), (5, 5))
            self.assertEqual(u.low, v.low)
            self.assertNotEqual(u.release, v.release)
            self.assertEqual(observe(5, 2, old.pop), u)
            self.assertEqual(observe(5, 2, new.pop), v)

    def test_strict_growth(self):
        for start in range(4, 100):
            states = list(model(start, 1000))
            self.assertTrue(all(i < j for (i, _), (j, _) in zip(states, states[1:])))
            self.assertTrue(all(b == 1-i % 2 for i, b in states))

    def test_replay_coordinates(self):
        for b in (0, 1):
            _, v = expected(5, table(b), 0)
            self.assertEqual((v.low.time, v.low.rays), (279615, 410318))
            self.assertEqual(v.release.time, 279621+30*b)


if __name__ == "__main__":
    main()
