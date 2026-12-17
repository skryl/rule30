"""Nonlinear carry tests, including the one-cell stationary branch."""

import unittest
from itertools import product

from research.double_tape.probe_logic.double_tape_probe_logic import gate, install, receiver, replay, ripple
from research.general.orbits.orbits import EXE, sample


class ProbeLogic(unittest.TestCase):
    def test_direction(self):
        self.assertEqual(ripple(0), (-12, -16, (0, 1, 2, 3, 0)))
        self.assertEqual(ripple(1), (-16, -17, (0, 3, 2, 1, 0)))

    def test_truth_table(self):
        for u, v, w in product((0, 1), repeat=3):
            row = install(u, v, w, 0)
            self.assertEqual((row[-12], row[-16], row[-17]), (u, v, w))
            for l, m in product((0, 1), repeat=2):
                change = (-17,)*l+(-16,)*m
                mid = v ^ (1-u) ^ m
                self.assertEqual(gate(u, v, w, 0, "python", full=False, change=change),
                                 (1-u, mid, w ^ l ^ (mid | (1-u))))

    def test_contact(self):
        p = receiver()
        x = p.board(0, 0)
        for u, b in product((0, 1), repeat=2):
            y = p.board(u, b)
            self.assertEqual([i+x.start for i, (a, d) in enumerate(zip(x.data, y.data))
                              if a != d], [p.shift-16]*b+[p.shift+j for j in (-15, -13, -12)]*u)
            r = replay(u, b, backend="python")
            self.assertEqual((r.output, r.hit), (u & (1-b), bool(u and not b)))
            self.assertEqual(r.states, (4, 0) if r.hit else (0, 2))

    def test_suffix(self):
        p = receiver()
        x = install(0, 0, 1, 8)
        y = p.board(1, 1)
        end = x.start+len(x.data)
        for j in (-11, end-200, end+50):
            before = sample(x, [(21, j+21, 150)], "python")[1]
            after = sample(y, [(0, j+p.shift, 150)], "python")[1]
            self.assertEqual(before, after)

    def test_validation(self):
        with self.assertRaises(ValueError):
            gate(1, 0, 1, 7)
        with self.assertRaises(ValueError):
            gate(1, 0, 1, change=(-15,))
        with self.assertRaises(ValueError):
            receiver().board(0, 2)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_long_write(self):
        self.assertEqual(gate(1, 1, 0, change=(-16, -17)), (0, 0, 1))
        self.assertEqual(replay(1, 0, full=True).retained, (0, 0, 1))
