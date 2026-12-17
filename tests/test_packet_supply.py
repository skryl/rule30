import itertools
import unittest

from research.general.packet_supply.packet_supply import prefix, prepare, replay
from research.general.packet_target.packet_target import advance, program


class SupplyTests(unittest.TestCase):
    def test_translated_extension(self):
        for p in ("00", "01", "10", "11", "1100", "101101"):
            for x in (0, 1):
                w = program(p)
                row, origin = prepare(w, 3*len(w), x)
                self.assertEqual(row, prefix(w*3, x))
                self.assertEqual(origin, 3+482*3*len(w))

    def test_one_site(self):
        for p in ("11", "001101"):
            r, n = prepare(program(p), 9, 1)
            q, m = prepare(program(p), 9, 0)
            self.assertEqual(n, m)
            self.assertEqual(r ^ q, 1 << (n-2))

    def test_returns(self):
        for p in ("00", "11", "1011", "010011"):
            w = program(p)
            row, origin = prepare(w, 7)
            mask = (1 << (origin-482*len(w)-3))-1
            later = advance(row, 330*len(w))
            self.assertEqual(later & mask, (row >> (482*len(w))) & mask)

    def test_all_gates(self):
        for x, b, d in itertools.product((0, 1), repeat=3):
            events = list(replay(((b, d),), 5, x))
            for e in events:
                self.assertEqual((e.x, e.b, e.stored), (x, b, d))
                x = d ^ (x & b)
                self.assertEqual(e.incoming, x)

    def test_persistent(self):
        p = program("111010")
        a = list(replay(p, 12, 1))
        b = list(replay(p, 12, 1, (4, 1-a[4].written)))
        self.assertEqual(a[:4], b[:4])
        for x, y in zip(a[5:], b[5:]):
            self.assertEqual(x.stored, y.stored)
            self.assertEqual(x.x, 1-y.x)
            self.assertEqual(x.written, 1-y.written)

    def test_reset(self):
        p = program("11100010")
        a = list(replay(p, 9, 0))
        b = list(replay(p, 9, 0, (0, 0)))
        self.assertNotEqual(a[2].x, b[2].x)
        self.assertEqual(a[3:], b[3:])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            prepare((), 3)
        with self.assertRaises(ValueError):
            prepare(((1, 1),), -1)
        with self.assertRaises(ValueError):
            list(replay(((1, 1),), 2, change=(2, 1)))
