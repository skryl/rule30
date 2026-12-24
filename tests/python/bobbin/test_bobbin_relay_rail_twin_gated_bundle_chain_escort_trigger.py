"""Stationary trigger banks and individual trajectories."""

from random import Random
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_trigger import (
    View, address, clock, frame, meet, snapshots, trigger, width,
)


class TestEscortTrigger(TestCase):
    def test_address(self):
        rng = Random(3435)
        for d in [2, 3, 19, 4326, 2**65+6]:
            for _ in range(200):
                r = rng.randrange(d)
                a, b = rng.randrange(64*d), rng.randrange(64*d)
                j = address(d, r, a, b)
                self.assertLessEqual(j+2, width(d))
                self.assertEqual(j%15, 0)
                t, r0 = divmod(j//15-1, d)
                b0, a0 = divmod(t, 64*d)
                self.assertEqual((r0, a0, b0), (r, a, b))
        self.assertEqual(181116*width(4326)*4326, 3897212488187631570174672)

    def test_snapshot(self):
        for g in [2, 3, 5, 8]:
            for w, bits in enumerate(snapshots(g, range(g-1))):
                self.assertEqual(bits, [int(x == w) for x in range(g-1)])
                self.assertEqual(sum(frame(g, w)), 4*g)

    def test_clock(self):
        rng = Random(4433)
        for _ in range(100):
            g, d = rng.randint(4, 16), rng.randint(2, 9)
            i, a, b = rng.randint(1, 60), rng.randint(2, 9), rng.randint(3, 11)
            n = a*(i//d)+b
            bits = iter([1]*(i-1)+[0])
            seen = []
            p = meet(clock(g, d, lambda _: next(bits)),
                     trigger(g, d, i%d, a, b, 1, lambda w: seen.append(w) or 1))
            self.assertEqual(seen, [(0, 408-21796, 1)])
            span = (d-1)*i+n
            self.assertEqual(p, View(15*((8229*g-1)*span+i-n), 181116*g*span))

    def test_dark(self):
        self.assertEqual(list(trigger(12, 3, 2, 3, 8, 5, lambda _: 0)), [])

    def test_bounds(self):
        with self.assertRaises(ValueError):
            frame(6, 5)
        with self.assertRaises(ValueError):
            address(8, 8, 0, 0)
        with self.assertRaises(ValueError):
            address(5, 0, 4, 320)


if __name__ == "__main__":
    main()
