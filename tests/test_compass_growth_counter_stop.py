import unittest

from research.compass_growth.counter_stop.compass_growth_counter_stop import Board, Config, edit, replay, step
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


class TestCompassGrowthCounterStop(unittest.TestCase):
    def test_finite_seed_and_tails(self):
        for x in range(4):
            for y in range(4):
                d = Board(x, y)
                z = d.encode()
                self.assertEqual((len(z.left), z.right), (143, "0"))
                self.assertEqual(z.data[:7], "0000110")
                self.assertEqual(z[d.terminal], int(y % 2 == 0))
                # Independent seed calculation from the whole one-pulse cone.
                _, (bits,) = sample(Row("1"), [(d.epoch, d.epoch+d.aux, 1-d.aux)], "python")
                self.assertEqual(z.data[7:], bits)

    def test_all_small_halting_and_cycling_inputs(self):
        for x in range(4):
            for y in range(4):
                with self.subTest(x=x, y=y):
                    run = replay(x, y, 3, "python")
                    c = Config("testY0", x, y)
                    for i, e in enumerate(run.events):
                        self.assertEqual(e.config, c)
                        self.assertEqual(e.old ^ e.flag, e.written)
                        if i:
                            a = run.events[i-1]
                            self.assertEqual(e.tick, a.tick+a.delay)
                        c = step(c)
                    if y % 2:
                        self.assertEqual((run.halt, run.first), (2*y+1, 26*(x+y+1)))
                        self.assertEqual(c, Config("stop", x+y, 0))
                        self.assertEqual(step(c), c)
                    else:
                        self.assertIsNone(run.first)
                        self.assertIsNone(run.halt)
                        self.assertEqual(run.events[-1].config, Config("testY0", x+y, 0))
                        self.assertGreater(run.ticks, 26*(x+y+1))

    def test_one_cell_controls_both(self):
        for x, y in ((0, 0), (0, 1), (1, 0), (1, 2), (2, 3)):
            d = Board(x, y)
            a, b = d.encode(), edit(d.encode(), d.terminal)
            changes = [i+a.start for i, (s, t) in enumerate(zip(a.data, b.data)) if s != t]
            self.assertEqual(changes, [d.terminal])
            live = replay(x, y, 2, "python")
            other = replay(x, y, 2, "python", flipped=True)
            self.assertEqual({live.first, other.first}, {None, d.alarm})
            self.assertEqual({live.halt, other.halt}, {None, 2*y+1})
            for u, v in zip(live.events[:2*y+1], other.events):
                self.assertEqual((u.config.x, u.config.y), (v.config.x, v.config.y))
                self.assertEqual((u.old, u.flag, u.written), (v.old, v.flag, v.written))
                self.assertNotEqual(u.aux, v.aux)
                self.assertNotEqual(u.config.pc, v.config.pc)
            self.assertNotEqual(live.events[2*y].exit, other.events[2*y].exit)

    def test_stationary_word(self):
        for x, y in ((2, 3), (2, 2)):
            d = Board(x, y)
            # Check every site of the detector by scalar nearest-neighbor stepping.
            rows = list(d.encode().cone(-2, 1, d.alarm))
            hits = [t for t, bits in enumerate(rows) if bits == (0, 0, 1, 1)]
            self.assertEqual(hits, [d.alarm] if y % 2 else [])

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        a = replay(2, 3)
        self.assertNotEqual(a.backend, "python")
        self.assertEqual((a.halt, a.first), (7, 156))
        b = replay(2, 3, backend="python")
        self.assertEqual(a.events, b.events)
        self.assertEqual(replay(2, 2).events, replay(2, 2, backend="python").events)

    def test_validation(self):
        for call in (lambda: Board(-1, 0), lambda: Board(1, -1), lambda: replay(0, 0, 0),
                     lambda: edit(Row("111"), -1)):
            with self.assertRaises(ValueError):
                call()
