"""Cross-check the phase compiler against direct Rule 30 evolution."""

from itertools import product
from unittest import TestCase

from research.general.dyadic_chain.dyadic_chain import Orbit, feedback, parse, seed, start
from research.general.switch_chain.switch_chain import Record, advance, prepare


class TestDyadic(TestCase):
    def test_prefixes(self):
        self.assertEqual(seed(24), 0x17eff0b)
        self.assertEqual(seed(31), 0xbf7f859f)
        for n in range(21):
            row, origin = prepare([], n, 1)
            self.assertEqual(seed(origin), row)

    def test_taps(self):
        self.assertEqual(Orbit(3).taps, [18, 20, 21, 24, 27, 28, 31])
        self.assertEqual(Orbit(3, False).taps, [8, 10, 13, 14, 18, 20, 21])
        for linked in (True, False):
            orbit = Orbit(3, linked)
            self.assertEqual(orbit.period, 128)
            self.assertEqual(len(set(orbit.rows)), 128)
            for i in range(7):
                self.assertEqual(sum(orbit.triggers(i)) % 2, 1)
                for m in range(128):
                    self.assertNotEqual(orbit.digit(m, i), orbit.digit(m+(1 << i), i))

    def test_bijections(self):
        for linked in (True, False):
            orbit = Orbit(3, linked)
            for m in range(128):
                x = orbit.digit(m, 0)
                events = list(orbit.replay(m))
                for raw in (True, False):
                    pairs = [orbit.record(m, i, raw) for i in range(3)]
                    self.assertEqual(orbit.dial(x, pairs, raw), m)
                for i, event in enumerate(events):
                    self.assertEqual(event.x, x)
                    self.assertEqual(event.tick, orbit.offset+orbit.stride*(m+start(i)))
                    y, d = orbit.record(m, i)
                    x = d ^ (x & y)
                    self.assertEqual(event.result, x)
                    self.assertEqual(event.target_ray, -orbit.taps[2*i+2])

    def test_physical_register(self):
        self.assertEqual(advance(seed(21), 12), 0x2eaeab)
        for a, b, c in product(range(2), repeat=3):
            value = 0x2eaea0 + 8*a + 2*b + c
            expected = 0x2eaea0 + 8*(1-a) + 2*(b ^ (1-a)) + (c ^ ((1-a) & b))
            self.assertEqual(advance(value, 256), expected)
        events = list(feedback(16))
        self.assertEqual(len(set(x[3:6] for x in events[:8])), 8)
        for k, d in product(range(2), repeat=2):
            _, t, old, a, _, _, e, result = events[8*k+d]
            self.assertEqual((t, old, a, e, result),
                             (2048*k+256*d, d, 1-d, 1-k, (1-k) ^ d))

    def test_substitution(self):
        for k, d, u in product(range(2), repeat=3):
            epoch = 2048*k+256*d
            row = advance(seed(24), epoch+16)
            row = (row & ~1) | u
            before = advance(row, (2048 if d else 256)-5)
            self.assertEqual(before & 1, u)
            self.assertEqual(advance(before, 5) & 1, 1-u)

    def test_program_bit(self):
        for d in (0, 1):
            row, j = prepare([Record(1, 0, d, 1)], 20, 1)
            self.assertEqual(advance(row, 12) ^ advance(seed(j), 12), d << (j-18))
            self.assertEqual((advance(row, 268) >> (j-21)) & 1, 1-d)

    def test_parse(self):
        self.assertEqual(parse('001101'), [(0, 0), (1, 1), (0, 1)])
        for invalid in ('', '101', '110z'):
            with self.assertRaises(ValueError):
                parse(invalid)
