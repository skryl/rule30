"""Every small input and perturbation on the two moving Reel stations."""
from itertools import product
import unittest

from research.double_relay.reel.double_relay_reel import (CATCH, SCAN, STORE, SWEEP, catcher, catches,
                               field, profile, rule, strip, sweep, update)
from research.general.packets.relay import evolve


class Contact(unittest.TestCase):
    def test_guard_and_stored_guard(self):
        for s, a, b, c in product(range(2), repeat=4):
            h = rule(a, b, c)
            d = (1-c) | (b & (1-a))
            unguarded = set()
            for tail in range(256):
                data = (field(a, b, c) + 128*tail) << 24
                x = data | (SCAN ^ s)
                self.assertEqual((evolve(x, 11) >> 12) & 1, h)
                q = evolve(x, 15) & 511
                self.assertEqual(q & 255, field(b, c, s))
                if (a, b, c) != (0, 1, 1) or tail & 1:
                    self.assertEqual(q >> 8, d)
                    self.assertEqual((1-b) | (q >> 8) if c else b, h)
                else:
                    unguarded.add(q >> 8)
                self.assertEqual(evolve(data | (STORE ^ s), 15) & 255,
                                 field(h, c, s)+128*(1-h))
            if (a, b, c) == (0, 1, 1):
                self.assertEqual(unguarded, {0, 1})

    def test_merge_before_second_high(self):
        for s, a in product(range(2), repeat=2):
            for east in range(4096):
                x = (SCAN ^ s) | ((field(a, 1, 1)+128*east) << 24)
                self.assertEqual(evolve(x, 19) & 31, 13 ^ s)

    def test_both_catches(self):
        for s, a, guard, flip in product(range(2), repeat=4):
            if not (a or guard):
                continue
            t = 22-s
            self.assertEqual(CATCH[s] >> 5, SCAN ^ s)
            for east in range(512):
                x = CATCH[s] | ((field(a, 1, 1)+128*guard+256*east) << 29)
                y = evolve(x, 11) ^ (flip << 17)
                expected = (1-a) ^ flip
                self.assertEqual((y >> 17) & 1, expected)
                self.assertEqual((evolve(y, 4) >> 13) & 1, expected)
                self.assertEqual(evolve(y, t-11) & 255,
                                 field(s ^ expected, 1, 1)+128*(s | expected))

    def test_catch_reentry(self):
        self.assertEqual(tuple(map(len, profile("catch"))), (3436, 99492))
        for a, edit in product(range(2), (None, 0, 8, 18)):
            samples = list(catches(catcher(a, "10100011"), 19, edit))
            for k, visit in enumerate(samples):
                before = a ^ (edit is not None and edit < k)
                after = before ^ (k == edit)
                self.assertEqual((visit.tick, visit.origin), (21*k, -8*k))
                self.assertEqual((visit.high, visit.emitted, visit.ninth, visit.result),
                                 (before, 1-after, 1-after, after))


class Sweep(unittest.TestCase):
    def test_contacts_exhaustive(self):
        for a, b, f, g in product(range(2), repeat=4):
            for east in range(16):
                x = SWEEP | ((field(a, b, 0)+128*east) << 16)
                u = evolve(x, 5) ^ (f << 14)
                v = evolve(u, 4) ^ (g << 3)
                expected = ((a ^ b) ^ f, b ^ g)
                self.assertEqual((1-((u >> 14) & 1), 1-((v >> 3) & 1)), expected)
                self.assertEqual(evolve(v, 1) & 127, field(*expected, 0))

    def test_profiles_and_raw_orbit(self):
        self.assertEqual(tuple(map(len, profile("sweep"))), (18, 627))
        self.assertEqual(tuple(map(len, profile("store"))), (113, 627))
        for l in (None, 0, 1):
            for a, b in product(range(2), repeat=2):
                row = strip(a, b, l, "0100111")
                visits = list(sweep(row, 5, store=l is not None))
                actual = list(row.cone(-40, 6, visits[-1].tick+10))
                q = (a, b) if l is None else update(l, a, b)
                for visit in visits:
                    self.assertEqual(visit.pair, q)
                    q = update(1, *q)
                    self.assertEqual(visit.result, q)
                    t, j = visit.tick, 40+visit.origin
                    self.assertEqual((actual[t+5][j+3], actual[t+9][j-4]), visit.contacts)
                    self.assertEqual((actual[t+10][j], actual[t+10][j-3]), q)

    def test_distinct_rewrites(self):
        for l, a, b in product((None, 0, 1), range(2), range(2)):
            row = strip(a, b, l, "110")
            for edit in (0, 4, 19):
                traces = []
                for mask in product(range(2), repeat=2):
                    visits = list(sweep(row, 42, store=l is not None, edit=edit, mask=mask))
                    q = (a, b) if l is None else update(l, a, b)
                    for k, v in enumerate(visits):
                        self.assertEqual(v.pair, q)
                        q = update(1, *q)
                        if k == edit:
                            q = tuple(i ^ f for i, f in zip(q, mask))
                        self.assertEqual(v.result, q)
                    traces.append(visits)
                for k in range(42):
                    self.assertEqual(len({tr[k].result for tr in traces}), 4 if k >= edit else 1)

    def test_validation(self):
        with self.assertRaises(ValueError):
            list(sweep(strip(0, 1), 2, edit=2))
        with self.assertRaises(ValueError):
            list(sweep(strip(0, 1), 2, mask=(0, 2)))
        with self.assertRaises(ValueError):
            list(catches(catcher(1), 0))


if __name__ == "__main__":
    unittest.main()
