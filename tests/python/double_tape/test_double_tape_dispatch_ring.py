"""Stationary physical carries and late, single-site reversals."""
import unittest

from research.double_tape.dispatch.double_tape_dispatch import compile_row
from research.double_tape.dispatch_ring.double_tape_dispatch_ring import certificates, install, replay, tape
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


class Ring(unittest.TestCase):
    def test_synchronization(self):
        certificates()

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "make preload_fast orbit_fast")
    def test_both_lanes_at_zero(self):
        self.assertTrue(tape(4).endswith(tape(2)))
        for q in range(2):
            board = install(compile_row((), 1-q), 4)
            a = replay(board)
            self.assertEqual(a.reply, (board.reply, q))
            for i, item in enumerate(a.readings):
                self.assertEqual(item.count, (2*q+i) % 4)
                self.assertEqual(item.overflow, int(item.count == 3))
                self.assertEqual(item.tick, board.tick(i))
                if i % 2:
                    self.assertEqual(item.site_zero, item.overflow)
            self.assertEqual(a.readings[1].tick, a.reply[0]+26667)
            self.assertEqual(a.readings[3].tick, a.reply[0]+53334)
            self.assertEqual((a.readings[1].site_zero, a.readings[3].site_zero), (q, 1-q))
            for flip in (0, 1):
                b = replay(board, flip=flip)
                self.assertEqual(a.reply, b.reply)
                for i, (u, v) in enumerate(zip(a.readings, b.readings)):
                    self.assertEqual(v.site_zero, u.site_zero ^ (i > flip))
                    self.assertEqual(v.guard_output, u.guard_output ^ (i >= flip))
                    self.assertEqual(v.count, u.count ^ (2*(i > flip)))


if __name__ == "__main__":
    unittest.main()
