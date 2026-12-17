from itertools import product
from unittest import TestCase

from research.compass_growth.counter_stop.compass_growth_counter_stop import Board
from research.double.live_cycle.double_live_cycle import State, delay, install, intervention, replay, snapshot, step
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class LiveCycleTest(TestCase):
    def test_verified_compiler(self):
        # LiveCycle.fastEncoder_eq identifies these words with the proof's encoding.
        for i, j, word, size, residue in (
            (0, 0, 57875, 1042, 16749539133195673433),
            (1, 2, 74032, 2835, 1880165991461751200),
            (2, 2, 34481033, 3612, 5578750562113394035),
        ):
            row = install(i, j)
            self.assertEqual((row.left, row.right), ("10", "0"))
            self.assertEqual(len(row.data), size)
            self.assertEqual(int(row.data, 2) % 18446744073709551557, residue)
            self.assertEqual(int(row.data[1-row.start:][::-1], 2), word)
            self.assertEqual(row.start+size-1, 1-Board(i, j).aux)

    def test_seven_labels_and_continuous_stop(self):
        for i, j in product(range(4), repeat=2):
            n = i+j
            p = Board(i, j).p
            d = delay(i, j)
            observed = replay(i, j, 2, "python")
            self.assertEqual(observed.hit, None if n%2 else d)
            self.assertEqual(observed.ticks, d+8*p+1)
            expected = State("drain", i, j)
            due = 0
            for v in observed.visits:
                self.assertEqual((v.tick, v.state), (due, expected))
                if v.window == "fixed":
                    if v.state.pc == "drain":
                        self.assertEqual(v.sensor, v.state.x == 0)
                    if v.state.pc.startswith("back"):
                        self.assertEqual(v.sensor, (v.state.y > 0) != (v.state.pc == "back1"))
                else:
                    self.assertGreaterEqual(v.tick, d)
                    if v.state.pc == "drain":
                        self.assertEqual(v.sensor, v.state.x == 0)
                    if v.state.pc.startswith("back"):
                        self.assertEqual(v.sensor, v.state.y == 0)
                expected = step(expected)
                due = v.tick+v.delay
            ring = [v for v in observed.visits if v.window == "moving"]
            if n%2:
                self.assertEqual(len(ring), 2*(4*n+2)+1)
                self.assertEqual([v.tick for v in ring if v.state == State("drain", n, 0)],
                                 [d, d+4*p, d+8*p])
                self.assertEqual([v.tick for v in ring if v.state == State("back0", 0, n)],
                                 [d+3*p, d+7*p])
            else:
                self.assertEqual(ring, [])
                self.assertEqual(observed.visits[-1].state, State("stop", n, 0))

    def test_snapshot_exterior(self):
        for i, j in ((0, 0), (1, 2), (3, 1)):
            fixed = [v for v in replay(i, j, 0).visits if v.window == "fixed"]
            radius = 64*(i+j)+120
            windows = [(v.tick, -radius, 2*radius+1) for v in fixed]
            _, bits = sample(install(i, j), windows, "python")
            for v, data in zip(fixed, bits, strict=True):
                self.assertEqual(snapshot(i+j, Row(data, -radius, "11", "101"), "python"), v.state)

    def test_last_sensor_only(self):
        for i, j in product(range(4), repeat=2):
            self.assertEqual(intervention(i, j, "python"),
                             ("grow", "addX1") if (i+j)%2 else ("stop", "grow"))

    def test_invalid_and_short_runs(self):
        for i, j in ((-1, 0), (0, -1)):
            with self.assertRaises(ValueError):
                install(i, j)
        with self.assertRaises(ValueError):
            replay(0, 0, -1)
        with self.assertRaises(ValueError):
            replay(1, 2, ticks=-1)
        with self.assertRaises(ValueError):
            snapshot(-1, Row(""))
        self.assertEqual(replay(1, 2, ticks=0).visits[0].state, State("drain", 1, 2))
        self.assertIsNone(replay(0, 0, ticks=delay(0, 0)-1).hit)
