import unittest

from research.compass_growth.counter_stop.compass_growth_counter_stop import LEFT, PATTERN, Config, step
from research.compass_growth.counter_wave.compass_growth_counter_wave import Board, guard, replay
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row


class TestCompassGrowthCounterWave(unittest.TestCase):
    def test_direct_encoding_and_prearrival_rays(self):
        for x in range(4):
            for y in range(4):
                d = Board(x, y)
                z = d.encode()
                self.assertEqual((z.start, z.left, z.right), (6, LEFT, "0"))
                self.assertEqual(z[d.pivot], y % 2)
                _, (suffix,) = sample(Row("1"), [(d.epoch, d.epoch+d.aux, 1-d.aux)],
                                      "python")
                self.assertEqual(cone(z, d.pivot, d.pivot-d.aux+1), suffix)
                rays = [(t, d.pivot+t, 2) for t in range(d.delay)]
                _, raw = sample(z, rays, "python")
                for t, word in enumerate(raw):
                    second = int(t+1 == d.delay and d.aux % 2)
                    self.assertEqual(word, str(y % 2)+str(second))

    def test_full_wall_on_write_tick(self):
        for x, y in ((0, 0), (1, 1), (1, 2), (0, 3), (2, 3), (3, 2)):
            d = Board(x, y)
            z = d.encode()
            gate = d.terminal-7
            lo = -143
            _, (wall,) = sample(z, [(d.delay, lo, d.terminal-lo+1)], "python")
            before = "".join(str(PATTERN >> ((18+i-gate) % 143) & 1)
                             for i in range(lo, gate))
            self.assertEqual(wall, before+"0000110"+str(1-y % 2))
            self.assertEqual(guard(d.pivot-6, d.delay, 1, 0),
                             guard(d.pivot-6, d.delay, 1, 1))

    def test_live_source_and_continuous_alarm(self):
        for x in range(4):
            for y in range(4):
                with self.subTest(x=x, y=y):
                    d = Board(x, y)
                    a = replay(x, y, 2, "python")
                    c = Config("testY0", x, y)
                    tick = 0
                    for e in a.events:
                        self.assertEqual((e.config, e.tick), (c, tick))
                        self.assertEqual(e.written, e.old ^ e.flag)
                        c = step(c)
                        tick += e.delay
                    last = a.events[2*y]
                    self.assertEqual((last.config, last.flag, last.aux),
                                     (Config(f"testY{y % 2}", x+y, 0), 1, y % 2))
                    self.assertEqual(a.received, 1-last.aux)
                    self.assertGreater(a.ticks, d.alarm)
                    self.assertEqual(d.alarm, 209*d.delay+26)
                    if y % 2:
                        self.assertEqual(c, Config("stop", x+y, 0))
                        self.assertEqual((a.halt, a.first), (2*y+1, d.alarm))
                        self.assertIsNone(a.reversed_first)
                        self.assertIsNone(a.erased_first)
                    else:
                        self.assertEqual(c, Config("testX0", x+y, 0))
                        self.assertIsNone(a.halt)
                        self.assertIsNone(a.first)
                        self.assertEqual(a.reversed_first, d.alarm)

    def test_marker_controls_both_writes(self):
        for x, y in ((0, 1), (1, 1), (0, 3), (2, 3), (0, 5)):
            d = Board(x, y)
            span = d.alarm-2*y
            _, (base,) = sample(d.encode(), [(2*y, -2-span, 4+2*span)], "python")
            i = d.contact+2+span
            self.assertEqual(base[i:i+2], "11")
            live = Row(base, -2-span)
            muted = Row(base[:i]+"00"+base[i+2:], -2-span)
            self.assertEqual([j+live.start for j, (a, b) in
                              enumerate(zip(live.data, muted.data)) if a != b],
                             [d.contact, d.contact+1])
            ray = d.pivot+2*y+d.ray-d.aux
            probes = [(1, ray+1, 1), (d.lag, -2, d.terminal+3), (span, -2, 4)]
            _, (a, b, c) = sample(live, probes, "python")
            _, (u, v, w) = sample(muted, probes, "python")
            self.assertEqual((a, u), ("1", "0"))
            self.assertEqual(b[:-1], v[:-1])
            self.assertEqual((b[-1], v[-1]), ("0", "1"))
            self.assertEqual(c, "0011")
            self.assertNotEqual(w, c)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        for x, y in ((2, 2), (2, 3)):
            a, b = replay(x, y), replay(x, y, backend="python")
            self.assertNotEqual(a.backend, "python")
            self.assertEqual(a.events, b.events)
            self.assertEqual((a.first, a.reversed_first), (b.first, b.reversed_first))
            self.assertEqual(a.received, b.received)

    def test_validation_and_first_transfer_only(self):
        for call in (lambda: Board(-1, 0), lambda: Board(1, -1), lambda: replay(0, 0, -1)):
            with self.assertRaises(ValueError):
                call()
        self.assertEqual(len(replay(1, 2, 0, "python").events), 5)
