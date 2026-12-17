"""The live borrow returns to a reusable nine-state packet."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve
from research.two.nine.two_nine import read
from research.two.nine_debit.two_nine_debit import Debit, RECEIVE, install, replay


class Receiver(unittest.TestCase):
    def test_guard(self):
        for bit in (0, 1):
            for suffix in range(128):
                x = 2+bit+(suffix << 2)
                for q in RECEIVE:
                    x = evolve((x << 19) | q, 13)
                self.assertEqual(read(x), 1 if bit else 2)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_causal_pair(self):
        program = [Debit(1, 0, 4, 7), Debit(4, 13, 6, 1)]
        a, b = (install(program, s) for s in (0, 1))
        self.assertEqual(a.start, b.start)
        self.assertEqual(a.data[:-12], b.data[:-11])
        self.assertEqual(replay(program, 0), [(0, 15, True, 2), (13, 12, False, 1)])
        self.assertEqual(replay(program, 1), [(0, 0, False, 1), (13, 13, False, 1)])

    def test_independent_widths(self):
        p = [Debit(511, 0, 30), Debit(4, 0, 2), Debit(4, 1 << 26, 28, 71)]
        self.assertEqual(replay(p, 8, right="111010"),
                         [(0, (1 << 30)-1, True, 2), (0, 3, True, 2),
                          (1 << 26, (1 << 26)-1, False, 1)])
