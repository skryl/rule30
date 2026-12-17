"""First reply, guarded carry feedback and modulo-four overflow."""
import unittest

from research.double_tape.dispatch.double_tape_dispatch import compile_row
from research.double_tape.dispatch_loop.double_tape_dispatch_loop import (
    Instruction, State, alternating, certificates, counter, graft, replay, seed,
)
from research.watch_head.fork.watch_head_fork import PRELOAD


class CarryLoop(unittest.TestCase):
    def test_certificates(self):
        certificates()

    def test_python_branch(self):
        for c in range(2):
            board = seed([(c, 1)], 0, backend="python")
            a, = replay(board).rounds
            self.assertEqual((a.site, a.tick, a.count, a.copy, a.command), (0, 0, c, c, 1))
            self.assertEqual(a.enables, (1-c, c))

    def test_graft(self):
        for q in (0, 1):
            p = compile_row((), 1-q)
            board = graft(p, alternating(2))
            result = replay(board)
            self.assertEqual(result.answer, (p.reply, q))
            a, b = result.rounds
            self.assertEqual((a.tick, a.site, a.count), (p.reply-1, 1, 2*q))
            self.assertEqual((b.tick, b.site, b.count), (p.reply-1+5514, -5238, 2*q+1))
            self.assertEqual(b.overflow, q)

    @unittest.skipUnless(PRELOAD.is_file(), "make preload_fast for the long orbit")
    def test_counter_and_late_carry(self):
        table = (Instruction("halt"),)
        p = counter(table, State(0, 1, 2), 0)
        board = graft(p, alternating(6))
        a = replay(board)
        b = replay(board, flip=2)
        self.assertEqual(a.answer, b.answer)
        self.assertEqual(a.answer, (p.reply, 1))
        for i, (u, v) in enumerate(zip(a.rounds, b.rounds)):
            self.assertEqual(u.count, (2+i) % 4)
            self.assertEqual(v.count, (2+i+2*(i > 2)) % 4)
            self.assertEqual(u.overflow, int(u.count == 3))
            self.assertEqual(v.overflow, int(v.count == 3))
            self.assertEqual(v.copy, u.copy ^ (i >= 2))
            self.assertEqual(v.digit, u.digit ^ (i > 2))
            self.assertEqual(u.command, u.copy)
            self.assertEqual(v.command, v.copy)

    @unittest.skipUnless(PRELOAD.is_file(), "make preload_fast for mixed scripts")
    def test_program_and_continuation(self):
        script = ((1, 1), (1, 0), (0, 1), (0, 0))
        a, b = (seed(script, q) for q in (0, 1))
        self.assertEqual(a.row.data[:-2], b.row.data[:-2])
        self.assertTrue(a.row.data[:-2].endswith(seed(script[:2], 1).row.data[:-2]))
        for q, board in enumerate((a, b)):
            for (c, polarity), item in zip(script, replay(board).rounds):
                self.assertEqual((item.count, item.copy), (2*q+c, q ^ c))
                q ^= polarity
                self.assertEqual(item.command, q)


if __name__ == "__main__":
    unittest.main()
