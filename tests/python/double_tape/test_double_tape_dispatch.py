"""Independent packed Rule 30 checks for the recurring two-register controls."""
from pathlib import Path
import unittest

from research.double_relay.guard.double_relay_guard import Batch
from research.double_tape.dispatch.double_tape_dispatch import (
    Instruction, State, certificates, compile_row, counter, replay, seams,
)


class Dispatch(unittest.TestCase):
    def test_tables(self):
        certificates()
        positions = seams()
        self.assertEqual(len(positions), 31*8)
        lean = Path(__file__).resolve().parents[3]/"Rule30"/"DoubleTapeDispatchSeam.lean"
        self.assertIn(hex(int.from_bytes(positions, "little")), lean.read_text())

    def check_branch(self, program, q):
        r = replay(program, 10)
        self.assertEqual(r.answer, (program.reply, q))
        self.assertEqual(r.terminal, (q, 1))
        self.assertEqual(r.enables, ((1-q, q),)*10)
        self.assertEqual(r.carries, r.states)
        self.assertEqual(r.copies, r.states)
        for a, b in zip(r.states, r.states[1:]):
            self.assertEqual(a[1-q], 0)
            self.assertEqual(a[q], 1-b[q])
        return r

    def test_guard_operand(self):
        for s in (0, 1):
            for b in (0, 1, 256):
                p = compile_row((), s, amount=b, backend="python")
                r = self.check_branch(p, int(s == b == 0))
                self.assertEqual(r.guard, (1-s, 1))

    def test_batch(self):
        for d in (0, 1):
            p = compile_row((), 4, batches=[Batch(d, 1)], mask=16, backend="python")
            self.assertEqual(self.check_branch(p, 1-d).guard, (1-d, 1))

    def test_counter(self):
        for op in ("halt", "incX"):
            p = counter((Instruction(op, 0),), State(0, 0, 1), 0, backend="python")
            self.check_branch(p, int(op == "halt"))

    def test_state_and_carry(self):
        for q in (0, 1):
            p = compile_row((), 1-q, backend="python")
            r = self.check_branch(p, q)
            c = replay(p, 10, change=(2, "carry"))
            s = replay(p, 10, change=(1, "state"))
            for i, pair in enumerate(r.states):
                self.assertEqual(c.copies[i][q], pair[q] ^ (i >= 2))
                self.assertEqual(c.states[i][q], pair[q] ^ (i >= 6))
                self.assertEqual(s.states[i][q], pair[q] ^ (i >= 1))

    def test_cross(self):
        p = compile_row((), 0, backend="python")
        a = replay(p, 12)
        k = 1-a.states[0][1]
        b = replay(p, 12, change=(k, "A"))
        self.assertEqual(a.states[k+1], (0, 0))
        self.assertEqual(b.states[k+1], (1, 0))
        self.assertEqual((a.carries[k][1], b.carries[k][1]), (1, 1))
        for i in range(k+8, 12):
            self.assertNotEqual(a.states[i][1], b.states[i][1])
            self.assertNotEqual(a.carries[i][1], b.carries[i][1])


if __name__ == "__main__":
    unittest.main()
