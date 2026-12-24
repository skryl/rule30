"""Independent command, turn and return checks for the guard observer."""

from random import Random
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_guard_run import (
    check, rates, run, width,
)


class TestEscortGuardRun(TestCase):
    def test_rates(self):
        self.assertEqual(rates(4326)[1], 37437206)
        self.assertEqual(2*181116*width(4326)*4326, 7794424976375263140349344)
        for d in range(1, 64):
            beta, units = rates(d)
            self.assertEqual(beta%(2*d), 2%(2*d))
            self.assertEqual(units-beta, 2*d)
            self.assertGreater(beta*(d+2), units*d)

    def test_paths(self):
        rng = Random(792)
        for _ in range(125):
            d = rng.randint(1, 12)
            i = rng.randrange(120)
            a = d+rng.randint(2, 8)
            b = a+rng.randint(1, 7)
            stop = bool(rng.randrange(2))
            n, endpoint = check(d, i, a, b, stop, rng.randrange(20))
            self.assertGreater(n, i)
            self.assertEqual(endpoint is None, stop)

    def test_rearming(self):
        i, travel = 6, 0
        for a, b in [(7, 10), (6, 7), (7, 15), (12, 13)]:
            n, p = check(3, i, a, b, False, travel)
            travel += n-i
            self.assertGreater(p.time, 0)
            i = n
        self.assertIsNone(check(3, i, 5, 8, True, travel)[1])

    def test_inactive(self):
        samples = []
        self.assertIsNone(run(4, 2, 7, 9, lambda p: samples.append(p) or "0"))
        self.assertEqual(len(samples), 1)

    def test_errors(self):
        with self.assertRaises(ValueError):
            run(3, 1, 5, 5, lambda _: "0")
        with self.assertRaises(ValueError):
            run(4, 0, 8, 9, lambda p: "1" if p[2] == 1 else "00")


if __name__ == "__main__":
    main()
