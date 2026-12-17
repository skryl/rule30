import unittest

from research.compass_growth.counter_joint.compass_growth_counter_joint import MACHINE, Cursor, pack, pc, replay
from research.general.orbits.orbits import EXE
from research.two_ray.overview.two_ray import State, validate


class TestJoint(unittest.TestCase):
    def test_closed_growth(self):
        validate(MACHINE, State(1, 0, 0))
        self.assertEqual(len(MACHINE), 51)
        trial = replay(pack(0, 0, 1), 2, "python")
        self.assertEqual(trial.through, 21768)
        self.assertEqual(len(trial.events), 28)
        handoffs = [v for v in trial.events if v.raw == v.cursor.fast]
        self.assertEqual([v.tick for v in handoffs], [1154, 3732, 8887, 16613])
        self.assertEqual([v.written for v in handoffs], [1, 0, 1, 0])
        self.assertEqual([v.result[1:] for v in handoffs], [(0, 1), (3, 0), (0, 3), (9, 0)])
        self.assertIsNone(trial.first)
        for e in trial.events:
            self.assertEqual(e.state.step(MACHINE), e.result)

    def test_late_release(self):
        w = pack(0, 0, 1)
        natural, changed = replay(w, 2), replay(w, 2, "python", True)
        self.assertEqual((changed.edge, changed.pressed, changed.first), (528, 16614, 17670))
        self.assertEqual(natural.events[:-1], changed.events[:-1])
        self.assertEqual(natural.events[-1].state, changed.events[-1].state)
        self.assertEqual(natural.events[-1].result, State(pc(0, 0, 0), 9, 0))
        self.assertEqual(changed.events[-1].result, State(pc(0, 1, 0), 9, 0))
        self.assertIsNone(natural.first)

    def test_one_step_per_source_and_speed(self):
        trial = replay(pack(1, 0, 0), 1, "python")
        for a, b in zip(trial.events, trial.events[1:]):
            self.assertEqual(a.tick+a.delay, b.tick)
            old, new = a.cursor, b.cursor
            if old.active != trial.edge:
                previous = old.active, old.slow, old.quick
            elif a.written:
                previous = old.quick, old.slow, old.active
            else:
                previous = old.slow, old.active, old.quick
            for i, j in zip(previous, (new.active, new.slow, new.quick)):
                self.assertLessEqual(abs(i-j), a.delay)
            self.assertEqual(a.result, b.state)

    def test_halting_input(self):
        w = pack(0, 0, 0)
        trial = replay(w, 1, "python")
        self.assertEqual(trial.first, 1071)
        self.assertEqual(trial.events, ())
        with self.assertRaises(ValueError):
            replay(w, press=True)
        with self.assertRaises(ValueError):
            replay(w, 0)

    def test_all_three_positions(self):
        for x in (0, 1, 15):
            for y in (0, 1, 8):
                for b in range(2):
                    for d in range(2):
                        for k in range(4):
                            edge = 528
                            c = Cursor(d, b, k, edge-143*((2+2*b)*x+k), edge-286*y, edge-572*y)
                            self.assertEqual(c.read(edge), State(pc(d, b, k), *((y, x) if d else (x, y))))
        with self.assertRaises(AssertionError):
            Cursor(1, 1, 0, 0, 0, 1).read(0)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        w = pack(1, 1, 1)
        a, b = replay(w, 1, press=True), replay(w, 1, "python", True)
        self.assertEqual(a.events, b.events)
        self.assertEqual(a.first, b.first)
