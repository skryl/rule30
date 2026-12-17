import unittest

from research.watch.program.watch_program import WALL
from research.watch.vault.watch_vault import (Cell, cyclic_rail, data, increments, inverse, layout, patch, program,
                         rail, replay)


class Vault(unittest.TestCase):
    def test_literal(self):
        for extra in (0, 5, 1 << 72):
            self.assertEqual(data(0, extra) ^ data(1, extra), 1 << 46)
            self.assertEqual(data(1, extra) >> 74, extra)

    def test_closure(self):
        for cs in ([(0, 1)], [(2, 1), (0, 0)]):
            q = cyclic_rail(cs, 2500)
            self.assertEqual(inverse(program(cs), q), q)
            self.assertEqual(cyclic_rail(cs, 700), q[:700])

    def test_cycle(self):
        a = replay([(0, 1)], rounds=7)
        b = replay([(0, 1)], rounds=7, and_change=1)
        self.assertEqual(b.edit, Cell(972, -300, 0))
        for j, (u, v) in enumerate(zip(a.visits, b.visits)):
            self.assertEqual(u.before, Cell(748*j, 47-264*j, j % 2))
            self.assertEqual(u.product, Cell(748*j+224, -36-264*j, j % 2))
            self.assertEqual(u.restored.bit, j % 2)
            self.assertEqual(u.after.bit ^ v.after.bit, int(j >= 1))

    def test_switch(self):
        a = replay([(1, 1)], rounds=3)
        b = replay([(1, 1)], rounds=3, switch=0)
        self.assertEqual(b.edit, Cell(614, -177, 0))
        self.assertEqual(a.visits[0].restored, b.visits[0].restored)
        self.assertNotEqual(a.visits[0].after, b.visits[0].after)
        self.assertNotEqual(a.visits[1].product, b.visits[1].product)

    def test_mixed(self):
        cs = [(0, 1), (1, 0), (1, 1)]
        for initial in (0, 1):
            a = replay(cs, rounds=2, initial=initial, extra=0xBAD)
            x = initial
            for (d, b), v in zip(cs*2, a.visits):
                self.assertEqual(v.before.bit, x)
                self.assertEqual(v.argument.bit, b)
                x = 1-(x & b)
                self.assertEqual(v.after.bit, x)
                self.assertEqual(v.after.tick-v.before.tick, 748+30*increments(d, b))
                self.assertEqual(v.after.site-v.before.site, -264-12*increments(d, b))

    def test_station(self):
        cs = [(1, 1)]
        a = replay(cs)
        b = replay(cs, change=0)
        self.assertEqual(a.visits[0].before, Cell(0, 13631, 0))
        self.assertEqual(a.first, 34173)
        self.assertEqual(b.edit, Cell(0, 13631, 1))
        self.assertEqual(b.stable, 34232)

    def test_following_program(self):
        y = replay([(0, 1)], ["1230"], "1?", initial=1)
        self.assertEqual([b for _, b in y.accumulator], [1, 0, 0])
        self.assertIsNone(y.first)

    def test_wall(self):
        info, _ = layout([])
        start, row = patch([])
        left = rail([], size=info.extent+155)
        self.assertEqual(start, 1+info.origin-info.extent)
        self.assertEqual(left[:info.extent], row[:info.extent][::-1])
        self.assertEqual(left[info.extent:], WALL)

    def test_errors(self):
        with self.assertRaises(ValueError):
            replay([(0, 1)], rounds=1, and_change=0)
        with self.assertRaises(ValueError):
            replay([(0, 0)], rounds=1, initial=1, change=0)
        with self.assertRaises(ValueError):
            increments(-1, 0)
