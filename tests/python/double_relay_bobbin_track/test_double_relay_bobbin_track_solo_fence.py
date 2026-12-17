from unittest import TestCase

from research.double_relay_bobbin_track.solo_fence.double_relay_bobbin_track_solo_fence import (
    SITE, SOURCE, assemble, control, generated, replay,
)
from research.general.orbits.orbits import sample


class FenceTests(TestCase):
    def test_repeated(self):
        plan = ((10, 4), (23, 6), (10, 8), (12, 5))
        for east, bits in (("", (0, 1, 1, 1)), ("0011", (0, 1, 0, 0)), ("111", (0, 0, 0, 0))):
            b = assemble(east, plan)
            actual = replay(b)
            self.assertEqual(actual.launches, bits)
            self.assertEqual(actual.hits, tuple(f.receipt - 1 for f, z in zip(b.flights, bits) if z))
            windows = [(t, SITE, 1) for t in range(b.through + 1)]
            self.assertEqual("".join(sample(b.row, windows, "python")[1]), actual.column)
            for i, f in enumerate(b.flights):
                edited = replay(b, i)
                self.assertEqual(edited.column[:f.receipt], actual.column[:f.receipt])
                self.assertNotEqual(edited.column[f.receipt], actual.column[f.receipt])
                self.assertEqual(f.receipt - 1 in edited.hits, not bits[i])
                _, raw = sample(b.row, windows, "python", flip=(f.tick, f.site))
                self.assertEqual(edited.column, "".join(raw))

    def test_strict(self):
        b = assemble("101001", ((7, 5), (13, 17), (10, 7)))
        for f in b.flights:
            ray = f.site - f.tick
            _, values = sample(b.row, [(t, ray + t, 2) for t in range(f.tick)], "python")
            pins = tuple(sum(int(w[j]) << t for t, w in enumerate(values)) for j in (0, 1))
            self.assertEqual(pins, f.pins)
            self.assertEqual(control(f.tick, f.hops, pins),
                             "".join(str(b.row[ray-1-i]) for i in range(2*f.hops+1)))

    def test_generated(self):
        for w, data, tick, changes in (("1", "01", 3584, 1751), ("11", "101", 27264, 13701)):
            q, b = generated(w)
            f, = b.flights
            self.assertEqual(q, data)
            self.assertIn("1", list(SOURCE.states(w, 2))[0][1])
            self.assertEqual((f.tick, f.site), (tick, tick - 9))
            result = replay(b)
            self.assertEqual(result.changes, (changes,))
            self.assertEqual(result.hits, (f.receipt - 1,) if q[0] == "1" else ())
            altered = replay(b, 0)
            self.assertEqual(altered.column[:f.receipt], result.column[:f.receipt])
            self.assertEqual(f.receipt - 1 in altered.hits, q[0] == "0")

    def test_prefix(self):
        b = assemble("1", ((1, 2), (1, 2)), prefix="000001")
        self.assertEqual(b.row.data[::-1][1:7], "000001")
        self.assertEqual(replay(b).column[6], "1")
        for f in b.flights:
            self.assertEqual(len(control(f.tick, f.hops, f.pins)), 2*f.hops+1)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            control(15, 6, (1 << 15, 0))
        with self.assertRaises(ValueError):
            assemble("1", ((1, 1),))
        with self.assertRaises(ValueError):
            generated("001")
