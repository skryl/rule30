"""Arithmetic checks for Beacon. Raw Rule 30 replay is a separate command."""

from random import Random
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_beacon import (
    LANES, allow, check, hear, pin, rates, seek, wall, wide,
)


class TestEscortBeacon(TestCase):
    def test_sizes(self):
        self.assertEqual(882*719, 634158)
        self.assertEqual(13500*634158, 8561133000)
        self.assertEqual(543348*rates(634158)[1], 220258945633962283776000)

    def test_wide(self):
        for d in (882, 2646, 634158):
            for f in (10**25, 2**171):
                for delta in (0, 1, 900*d, 900*d+1):
                    point = wall(f-delta, -f+2*delta)
                    self.assertEqual(wide(point, d), delta <= 900*d)
                    if delta in (0, 900*d+1):
                        self.assertEqual(allow(point, 13500*d), not delta)

    def test_seek(self):
        p = wall(200, -200)
        for offset in (1, 9, 18):
            entries = {}
            for k in range(20):
                point = wall(200-k, -200+2*k)
                if k <= offset:
                    entries[pin(point)] = str(int(not k))
            self.assertEqual(seek(point, lambda t: wide(t, 1)
                                  and t.rays >= 543348*(200-offset), entries.pop), p)
            self.assertFalse(entries)
        with self.assertRaises(ValueError):
            hear(p, 10, lambda _: "1")

    def test_branch(self):
        # Six consecutive transitions of a real five-label table.
        slots = 5*147

        def pack(pc, f, x, y):
            return 147*pc+21+slots*(f*2**x*3**y-12)

        # 0 incX -> 1, 1 incY -> 2, 2 decX -> 2 or 3,
        # 3 decY -> 3 or 4, 4 halt.
        route = [(0, 0, 0), (1, 1, 0), (2, 1, 1), (2, 0, 1),
                 (3, 0, 1), (3, 0, 0), (4, 0, 0)]
        code = [pack(pc, 13*7**k, x, y) for k, (pc, x, y) in enumerate(route)]
        for j, n, h in zip(code, code[1:], (3, 2, 12, 6, 18, 6)):
            delay, _, sense = check(6*slots, code[0], j, n, h)
            self.assertEqual(delay, h*n-42*j)
            self.assertEqual(sense, h)

    def test_large(self):
        rng = Random(371)
        for d in (882, 1764, 634158):
            for h in LANES:
                for _ in range(20):
                    j = 147*rng.randrange(1, 2**160)+21
                    a = 42*d//h
                    n = a*(j//d)+a+21+147*rng.randrange(d//147)
                    delay, _, sense = check(d, 21, j, n, h)
                    self.assertEqual(sense, h)
                    self.assertEqual(delay, h*n-42*j)
                    self.assertLess(delay, 1152*d)


if __name__ == "__main__":
    main()
