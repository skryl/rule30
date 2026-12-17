import unittest

from research.watch.program.watch_program import WALL
from research.watch.ray.watch_ray import (Cell, LOADER, MASK, WORDS, execute, first_split, generate, hop,
                       key, reader, replay, unit, wire)
from research.watch.vault.watch_vault import data


class Ray(unittest.TestCase):
    def test_wire(self):
        row = WALL
        x = 0x1A0D943A5D
        history = []
        for _ in range(51):
            history.append(key(x))
            x = hop(x)
        left = row
        for a, b in reversed(history):
            out = bytearray()
            for value in left:
                a, b = value ^ (a | b), a
                out.append(a)
            left = bytes(out)
        self.assertEqual(wire(history, row), left)
        self.assertEqual(wire([], row), row)

    def test_raw_bit(self):
        for x in [*range(32), 0xFEDCBA9876543210, (1 << 200)-1]:
            self.assertEqual(execute(LOADER, x) & MASK, WORDS[1 if x & 1 else 3])
            for n in (0, 1):
                for b in (0, 1):
                    selected = (1-key(x)[1]) if b else (x & 1)
                    selected ^= (n+b) & 1
                    q = execute(unit(n, b, ()), x) & MASK
                    self.assertEqual(q, WORDS[1 if selected else 3])

    def test_remote_bit(self):
        for n in range(21):
            for v in (0, 1):
                x = (v+0xDC3568) << (2*n)
                for _ in range(n):
                    self.assertEqual(key(x), (0, 0))
                    x = hop(x)
                self.assertEqual(x & 1, v)

    def test_generated(self):
        r = reader(8, 10)
        self.assertEqual((r.common, r.depth, r.which), (672, 552, 1))
        self.assertEqual(r.keys, ((0, 0), (0, 1)))
        self.assertEqual(r.start_at, 68462)
        for i, (a, c) in zip(r.visits, zip(generate(0, 8, 10, data(0)), r.keys)):
            self.assertEqual(a, execute(r.before(i), r.initial))
            for e in r.history:
                self.assertEqual(e, key(a))
                a = hop(a)
            self.assertEqual(key(a), c)

    def test_station(self):
        r = reader(1, 3)
        self.assertEqual((r.common, r.depth, r.which), (156, 123, 1))
        a = replay(r, 1)
        b = replay(r, 3)
        self.assertEqual(a.live, Cell(748, 23601, 1))
        self.assertEqual(b.live, Cell(2244, 23601, 1))
        self.assertEqual(a.sight[1], Cell(871, 23679, 0))
        self.assertEqual(b.sight[1], Cell(2367, 23679, 1))
        self.assertEqual(a.loaded, Cell(1052, 23616, 0))
        self.assertEqual(b.loaded, Cell(2548, 23616, 1))
        self.assertEqual(a.first, 60083)
        self.assertEqual(b.stable, 61638)

    def test_wall(self):
        r = reader(0, 1, maps=())
        base, row = r.patch(0)
        self.assertEqual(base, 1+r.origin(0)-r.extent(0))
        q = r.rail(0, r.extent(0)+155)
        self.assertEqual(q[-155:], WALL)
        self.assertEqual(q[:-155], row[:r.extent(0)][::-1])

    def test_errors(self):
        with self.assertRaises(ValueError):
            reader(2, 2)
        with self.assertRaises(ValueError):
            reader(-1, 1)
        with self.assertRaises(ValueError):
            first_split(2, 6)
        with self.assertRaises(ValueError):
            reader(0, 2).rail(1)
