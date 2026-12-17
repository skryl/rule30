import unittest

from research.compass_growth.overview.compass_growth import distances
from research.compass_growth.counter_scale.compass_growth_counter_scale import (
    Config, decode, encode, initial, one_site, read, replay, sheet, step,
)
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row


class TestCompassGrowthCounterScale(unittest.TestCase):
    def test_full_patch_and_single_snapshot(self):
        for x in range(3):
            for y in range(3-x):
                d, t = initial(x, y)
                z = encode(x, y)
                _, (bits,) = sample(Row("1"), [(t, -t, 2*t+1)], "python")
                self.assertEqual(z, Row(bits, -2*t))
                self.assertTrue(z[-2*t] and z[0])
                for w in (d.precision, d.precision+1):
                    r = distances(w)[-1]
                    self.assertLess(r, 2*t)
                    local = Row(cone(z, -r, 1), -r, "1", "1")
                    self.assertEqual(decode(local, w), (x+y+1, t, Config("putX", x, y)))
                    self.assertEqual(read(local, d), Config("putX", x, y))

    def test_independent_program(self):
        for x, y in ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)):
            log = replay(x, y, 5)
            c = Config("putX", x, y)
            tick = 0
            levels = []
            for e in log.events:
                self.assertEqual((e.tick, e.config), (tick, c))
                self.assertEqual(e.old ^ e.flag, e.written)
                c = step(c)
                if e.wait is not None:
                    self.assertGreater(e.wait, 0)
                    tick += e.wait
                if e.received is not None:
                    levels.append(e.mass)
                    self.assertEqual(e.received, 1-e.aux)
                    self.assertEqual(e.target, 3*e.mass//2+1-e.received)
                    self.assertEqual(c.pc, "testY" if e.received else "correct")
            self.assertEqual(levels[0], x+y+1)
            self.assertEqual(tuple(i % 2 for i in levels), log.choices)
            self.assertEqual(levels[1:], [(3*i+1)//2 for i in levels[:-1]])
        self.assertEqual(replay(0, 0, 5).choices, (1, 0, 1, 1))

    def check_physical(self, backend):
        # Compare the adaptive suffix observer to a separate ordinary
        # light-cone replay of the whole finite patch, tick by tick.
        log = replay(0, 0, 3)
        requests = []
        for e in log.events:
            d = sheet(e.mass)
            requests.extend([(e.tick, e.tick+d.aux, 1-d.aux),
                             (e.tick+1, e.tick+1+d.ray, 1)])
            if e.received is not None:
                requests.append((e.tick+d.lag, e.tick+d.lag+d.aux, 1))
        windows = sorted(set(requests))
        used, words = sample(encode(0, 0), windows, backend)
        cells = dict(zip(windows, words))
        for e in log.events:
            d = sheet(e.mass)
            z = Row(cells[e.tick, e.tick+d.aux, 1-d.aux], d.aux)
            self.assertEqual((z[d.ray], z[d.ray+2], z[d.aux]), (e.old, e.flag, e.aux))
            self.assertEqual(read(z, d), e.config)
            self.assertEqual(int(cells[e.tick+1, e.tick+1+d.ray, 1]), e.written)
            if e.received is not None:
                self.assertEqual(int(cells[e.tick+d.lag, e.tick+d.lag+d.aux, 1]), e.received)
        return used

    def test_ordinary_cone(self):
        self.assertEqual(self.check_physical("python"), "python")

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        self.assertNotEqual(self.check_physical("auto"), "python")

    def test_marker_erasure(self):
        _, epoch = initial(0, 0)
        for e in replay(0, 0, 5).events:
            if e.received is None:
                continue
            d = sheet(e.mass)
            bit = d.ray-d.aux
            w = -2*d.finish-d.aux
            row = evolve(1 << -d.aux, epoch+e.tick)
            self.assertEqual(row >> w & 3, 3)
            muted = row ^ (3 << w)
            self.assertEqual((evolve(row, 1) >> bit & 1, evolve(muted, 1) >> bit & 1), (1, 0))
            self.assertEqual(evolve(row, d.lag) & 1, e.received)
            self.assertEqual(evolve(muted, d.lag) & 1, 1-e.received)

    def test_first_odd_exit(self):
        for x, y in ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1)):
            log = replay(x, y, 3, cut=True)
            self.assertIsNotNone(log.halt)
            self.assertEqual(log.choices, (0, 1) if x+y == 1 else (1,))
            self.assertTrue(all(e.command != "stop" for e in log.events[:-1]))
            last = log.events[-1]
            self.assertEqual(last.command, "stop")
            self.assertEqual(log.halt, last.tick+sheet(last.mass).lag)
            self.assertEqual(step(last.config, True), Config("stop", 0, 3*last.mass//2))
            self.assertEqual(step(last.config).pc, "correct")
        self.assertIsNone(replay(1, 0, 2, cut=True).halt)

    def test_lower_phase_switch(self):
        normal = replay(0, 0, 5)
        for m in (2, 3):
            log = replay(0, 0, 5, switch=m)
            self.assertEqual(log.switch.mass, m)
            self.assertGreater(log.switch.changed_in_window, 1)
            i = next(i for i, e in enumerate(log.events)
                     if e.mass == m and e.received is not None)
            self.assertEqual(normal.events[:i], log.events[:i])
            self.assertEqual(normal.events[i].config, log.events[i].config)
            ordinary = normal.events[i+1].config
            edited = log.events[i+1].config
            self.assertEqual((ordinary.x, ordinary.y), (edited.x, edited.y))
            self.assertEqual({ordinary.pc, edited.pc}, {"correct", "testY"})
            self.assertEqual(log.events[i].target, 4)
            self.assertEqual(log.events[-1].config, Config("evenX", 0, 6))
            self.assertEqual(log.events[-1].target, 6)

    def test_single_physical_edit(self):
        _, edit, visits = one_site("python")
        self.assertEqual(edit, (4295, 4270))
        self.assertEqual(len(visits), 20)
        self.assertEqual(visits[0], (6077, Config("testY", 0, 4)))
        self.assertEqual(visits[-1], (6341, Config("evenX", 0, 6)))
        for (_, a), (_, b) in zip(visits, visits[1:]):
            self.assertEqual(step(a), b)
        if EXE.is_file():
            self.assertEqual(one_site()[1:], (edit, visits))

    def test_validation(self):
        for call in (lambda: replay(-1, 0), lambda: replay(1, -1),
                     lambda: replay(2, 1, 3), lambda: sheet(-1),
                     lambda: replay(0, 0, 3, switch=1), lambda: replay(0, 0, 5, switch=4)):
            with self.assertRaises(ValueError):
                call()
