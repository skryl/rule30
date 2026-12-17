import unittest

from research.compass_growth.overview.compass_growth import distances
from research.compass_growth.counter.compass_growth_counter import (
    PC, Config, Layout, Slot, decode, initial, label, observe, redirect, replay, step,
)
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row


class TestCompassGrowthCounter(unittest.TestCase):
    def test_unit_instructions(self):
        self.assertEqual(step(Config(PC.testX, 0, 7)), Config(PC.testY, 0, 7))
        self.assertEqual(step(Config(PC.testY, 9, 0)), Config(PC.grow, 9, 0))
        self.assertEqual(step(Config(PC.testX, 1, 4)), Config(PC.putY, 0, 4))
        self.assertEqual(step(Config(PC.putY, 0, 4)), Config(PC.testX, 0, 5))
        self.assertEqual(step(Config(PC.testY, 4, 1)), Config(PC.putX, 4, 0))
        self.assertEqual(step(Config(PC.putX, 4, 0)), Config(PC.testY, 5, 0))
        self.assertEqual(step(Config(PC.grow, 4, 9)), Config(PC.testX, 5, 9))
        self.assertEqual(Config(PC.putY, 2, 1).bits, "100101101")

    def test_arbitrary_labels_and_registers(self):
        for pc in PC:
            for x, y in ((0, 0), (0, 1), (1, 0), (1, 1)):
                with self.subTest(pc=pc, x=x, y=y):
                    c = Config(pc, x, y)
                    d, p = initial(c)
                    self.assertEqual(d.report(p), c)
                    _, visits = replay(c, 1, "python")
                    self.assertEqual(visits[0].read.config, c)
                    for a, b in zip(visits, visits[1:]):
                        self.assertEqual(step(a.read.config), b.read.config)
                        self.assertEqual(a.tick+a.read.delay, b.tick)
                        self.assertEqual(a.read.next_tap, b.slot.tap)
                    self.assertEqual(visits[-1].read.config, Config(PC.testX, c.mass+1, 0))

    def test_local_snapshot(self):
        for pc in PC:
            c = Config(pc, 2, 1)
            d, p = initial(c)
            raw = d.encode(p, "python")
            self.assertEqual(raw.start, d.n-2*d.time(p))
            for w in (d.precision(0), d.precision(0)+1):
                r = distances(w)[-1]
                self.assertLess(r, -raw.start)
                cropped = Row(cone(raw, -r, r+1), -r, "1", "1")
                self.assertEqual(decode(cropped, w), (d, p, c))
                self.assertEqual(label(d, 0, cropped), pc)

    def test_literal_clock(self):
        _, log = replay(Config(PC.testX, 2, 1), 1, "python")
        self.assertEqual([v.tick for v in log], [0, 1, 2, 3, 4, 62, 63, 64, 65,
                                                   66, 67, 68, 74, 29762])
        self.assertEqual([v.read.config.pc for v in log if v.read.flag],
                         [PC.testX, PC.testY, PC.grow])
        for v in log:
            e = v.read
            self.assertEqual(e.old ^ e.flag, e.written)
            if e.config.pc == PC.testX:
                self.assertEqual(e.flag, e.config.x == 0)
            if e.config.pc == PC.testY:
                self.assertEqual(e.flag, e.config.y == 0)
        self.assertEqual(log[-1].read.ray, log[-2].read.ray)
        self.assertEqual(log[-1].read.old, log[-2].read.written)

    def test_single_bit_forces_zero_write(self):
        for pc in (PC.testX, PC.testY):
            c = Config(pc, 1, 1)
            d, p = initial(c)
            seed = d.encode(p, "python")
            r = d.ray(0)
            _, (bits,) = sample(seed, [(1, r+1, 1)], "python", flip=(0, r+2))
            self.assertEqual(seed[r+2], 0)
            self.assertEqual(int(bits), 1-seed[r])

    def test_completed_write_reroutes_whole_transfer(self):
        for x, y in ((0, 0), (1, 1), (2, 1)):
            _, edit, entry, (ordinary, edited) = redirect(x, y, 0, "python")
            n = x+y
            self.assertEqual(len(edited), 2*n+1)
            self.assertEqual(ordinary[0].config, Config(PC.testY, 0, n))
            self.assertEqual(edited[0].config, Config(PC.testX, n, 0))
            self.assertEqual(ordinary[-1].config, Config(PC.testY, n, 0))
            self.assertEqual(edited[-1].config, Config(PC.testX, 0, n))
            self.assertLess(edit[0], entry)
            if (x, y) == (1, 1):
                self.assertEqual((edit, entry), ((3, -10), 62))

    def test_tap_only_observer(self):
        c = Config(PC.testY, 1, 0)
        d, p = initial(c)
        row = d.encode(p, "python")
        r = d.aux(0)
        _, (bits,) = sample(row, [(1, r+1, d.n-r+1)], "python")
        event = observe(d, 0, row, Row(bits, r))
        self.assertEqual((event.next_pc, event.next_tap), (PC.grow, 1))
        self.assertEqual(event.delay, d.finish(1)-d.finish(0))

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_fresh_branch_on_same_orbit(self):
        name, log = replay(Config(PC.testX, 0, 0), 2)
        self.assertNotEqual(name, "python")
        self.assertEqual(len(log), 11)
        self.assertEqual(log[-1].tick, 252969)
        states = {v.read.config for v in log}
        for pc in (PC.testX, PC.testY):
            for x, y in ((0, 0), (0, 1), (1, 0)):
                self.assertIn(Config(pc, x, y), states)
        self.assertEqual(replay(Config(PC.testX, 0, 0), 1, "python")[1], log[:4])

    def test_validation(self):
        for call in (lambda: Layout(-1), lambda: Config(PC.grow, 0, -1),
                     lambda: redirect(1, 2, -1), lambda: decode(Row("1"), 2),
                     lambda: decode(Row("0"), 11), lambda: Layout(0).report(Slot(0, 7, 0)),
                     lambda: replay(Config(PC.putX, 1, 1), 0)):
            with self.assertRaises(ValueError):
                call()
