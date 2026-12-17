"""Local writes, independent geometric boundaries and the shared stationary test."""

import unittest

from research.double_tape.probe_counter.double_tape_probe_counter import calibrate
from research.double_tape.probe_distance.double_tape_probe_distance import STEP, countdown
from research.double_tape.probe_twin.double_tape_probe_twin import HALF, PERIOD, east, head, load, observe, receiver, register, replay, west
from research.general.orbits.orbits import cone, sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row


class ProbeTwin(unittest.TestCase):
    def test_clock_layout(self):
        c = calibrate(6)
        for m in range(8):
            self.assertEqual(c.word(7+8*m), head(m))
        self.assertEqual((HALF, PERIOD), (24*STEP, 48*STEP))

    def test_geometry(self):
        x = load(0, 1, reserve=20, program="011")
        self.assertEqual((x.start, x[x.start-1], x[x.start]), (west(0, 20), 0, 1))
        self.assertEqual(cone(x, -20, -17), "011")
        self.assertEqual((x[east(1)], x[east(1)+1]), (0, 1))
        self.assertEqual(cone(x, 11, 500), cone(countdown(0, 1), 11, 500))
        self.assertEqual(east(1)-east(0), 2792448)
        self.assertEqual(west(0)-west(1), 2*PERIOD)

    def test_all_short_writes(self):
        # Every half phase, including the intermediate odd phases.
        for m in range(8):
            for n in (0, 1):
                x = countdown(0, n)
                row = Row(f"{head(m):015b}"[::-1]+x.data, -17, right=x.right)
                words = sample(row, [(20, 8, 1), (21, 4, 1), (22, 6, 1)], "python")[1]
                after = int(words[0]), int(words[2]), int(words[1])
                if n:
                    target = head(m+3)
                    self.assertEqual(after, tuple(target >> j & 1 for j in (5, 1, 0)))
                else:
                    u, v, w = (head(m) >> j & 1 for j in (5, 1, 0))
                    self.assertEqual(after, (u, v ^ u, w ^ u))

    def test_short_force(self):
        for a in range(4):
            row = register(a, 1)
            forced = observe(row, a, 1, "python", force=True)[0]
            natural = observe(row, a, 1, "python")[0]
            self.assertEqual(forced.written, natural.opening)
            self.assertEqual(natural.written[:2], (1, 1-(a % 2)))
            self.assertEqual(packed(row.data[:15]), head(6*a))

    def test_receiver(self):
        for a in range(4):
            p = receiver(a)
            pos = replay(p, 1, "python")
            zero = replay(p, 1, "python", early=True)
            self.assertEqual((pos.hit, zero.hit),
                             ((True, False), (False, False), (False, True), (True, True))[a])
            self.assertEqual(pos.date, zero.date)

    def test_one_marker_in_gap(self):
        p = receiver(2)
        x = p.board(1, through=p.date)
        y = p.board(1, early=True, through=p.date)
        self.assertEqual((x.start, x[x.start], y.start, y[y.start]),
                         (west(2, p.date), 1, west(2, p.date), 1))
        k = p.marker-x.start
        self.assertEqual((x.data[k], y.data[k]), ("1", "0"))
        self.assertEqual(x.data[:k], y.data[:k])
        self.assertEqual(x.data[k+1:], y.data[k+1:])
        self.assertTrue(replay(p, 1, "python", early=True, trim=True).hit)

    def test_bounds(self):
        with self.assertRaises(ValueError):
            observe(register(0, 0), 0, 0, full=True)
        with self.assertRaises(ValueError):
            receiver(1).board(0, early=True)
        with self.assertRaises(ValueError):
            load(-1, 0)
