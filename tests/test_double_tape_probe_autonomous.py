"""Finite recurrence and local debit branches on a geometric register."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape.probe_autonomous.double_tape_probe_autonomous import local, marker, restored, script, width
from research.double_tape.probe_distance.double_tape_probe_distance import GAP
from research.double_tape.probe_machine.double_tape_probe_machine import Pair
from research.general.orbits.orbits import EXE


class Autonomous(unittest.TestCase):
    def test_sparse(self):
        pair = Pair(0, 0)
        self.assertEqual(width(pair), 14710)
        self.assertEqual(marker(pair, 0), 14)
        self.assertEqual(marker(pair, 2)-marker(pair, 1), GAP << 14710)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            marker(Pair(0, 0), -1)
        for lower, p, n in (("2", 0, 0), ("0", 3, 0), ("1", 0, -1)):
            with self.assertRaises(ValueError):
                restored(lower, p, n)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_recurrence(self):
        for word, p in (("0", 0), ("1", 1), ("10", 1)):
            self.assertEqual(restored(word, p, 1), ((p, 1, p), (p, 0, 1-p)))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(),
                         "build orbit_fast and preload_fast")
    def test_debits(self):
        for pair in (Pair(0, 0), Pair(0, 31), Pair(258, 17)):
            self.assertEqual(len(script(pair)), width(pair))
            a, b = pair.commands
            for p in (0, 1):
                for n in (0, 1):
                    event = local(pair, p, n)
                    q = p ^ (n == 0)
                    borrow = q and pair.x == 0
                    self.assertEqual(event.readings, (q,))
                    self.assertEqual(event.x.closed, (pair.x-q) % 4**(a.k+3))
                    self.assertEqual(event.y.closed, (pair.y-borrow) % 4**(b.k+3))
                    self.assertEqual(event.alarm, bool(borrow and pair.y == 0))
