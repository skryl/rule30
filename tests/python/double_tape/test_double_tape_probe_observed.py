"""A stationary carry alarm and the next physical register opening."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape.probe_observed.double_tape_probe_observed import first_test, program, replay
from research.general.orbits.orbits import EXE


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(),
                     "build orbit_fast and preload_fast")
class Observed(unittest.TestCase):
    def test_marker(self):
        p = program(0)
        a, b = p.switched(False), p.switched(True)
        self.assertEqual(a, p.board(1))
        self.assertEqual([a.start+i for i, (x, y) in enumerate(zip(a.data, b.data))
                          if x != y], [p.marker])
        self.assertEqual((a.right, a.left, a.start), (b.right, b.left, b.start))

    def test_shared(self):
        p = program(0)
        for early in (False, True):
            x = p.switched(early)
            for edit in (False, True):
                a = replay(p, x, edit=edit)
                self.assertEqual(a.sample, early)
                self.assertEqual(a.written, early ^ edit)
                self.assertEqual(a.wire, early == edit)
                self.assertEqual(a.hit, early == edit)
                self.assertEqual(a.next_amount, None if early else 5*int(edit))
                self.assertEqual(first_test(p, x, edit=edit), p.date if a.hit else None)

    def test_independent_later_endpoint(self):
        p = program(0)
        for n in (1, 2):
            a, b = [replay(p, p.board(n), edit=edit) for edit in (False, True)]
            self.assertEqual((a.hit, b.hit), (True, False))
            self.assertEqual((a.next_amount, b.next_amount), (0, 5))
