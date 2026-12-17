"""Both physical writes re-enter at the same pair of sites."""
import itertools
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.saved.double_tape_pent_saved import (CYCLE, DEC, HOLD, INC, PACKET, Instruction,
                                   replay)
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve
from research.two_feedback.five.two_feedback_five import PACKETS


def expected(u, v, e=0, f=0):
    lo, hi = v & 1, v >> 1
    s = lo+u.low+(hi if u.add else 0)
    w = (s & 1) ^ e
    if u.add:
        c = s >> 1
    else:
        c = hi ^ {"plain": 0, "down": w, "up": 1-w}[u.kind]
    return c+2*w, w+2*(c ^ u.high ^ f)


class Raw(unittest.TestCase):
    def test_packet(self):
        for kind in ("plain", "up", "down", "add"):
            for l, h, e, f in itertools.product(range(2), repeat=4):
                u = Instruction(kind, l, h)
                loop = u.loop()
                self.assertEqual(loop.period, 8245 if u.add else 7880)
                i = 6 if u.add else 1
                for v in range(4):
                    mid, dest = expected(u, v, e, f)
                    for pad in (0, 1, 91, 128, 255):
                        z = PACKETS[PACKET[v]] | pad << 8
                        for j, code in enumerate(loop.commands[2:-4]):
                            if j == i+10:
                                self.assertEqual(z & 255, PACKETS[PACKET[mid]])
                            z = (z << 19) | code
                            if j == i or j == i+11:
                                self.assertEqual(z >> 18 & 1, (l ^ u.add) if j == i else h)
                                z = evolve(z, 2) ^ ((e if j == i else f) << 18)
                                z = evolve(z, 11)
                            else:
                                z = evolve(z, 13)
                        self.assertEqual(z & 255, PACKETS[PACKET[dest]])

    def test_independent_pins(self):
        for kind in ("up", "down", "plain", "add"):
            base = Instruction(kind, 0, 0).loop().commands
            both = Instruction(kind, 1, 1).loop().commands
            i = 8 if kind == "add" else 3
            self.assertEqual([(j, a ^ b) for j, (a, b) in enumerate(zip(base, both)) if a != b],
                             [(i, 1 << 18), (i+11, 1 << 18)])

    def test_validation(self):
        for args in (("no", 0, 1), ("plain", 3, 0), ("add", 0, -1)):
            with self.assertRaises(ValueError):
                Instruction(*args)
        for edits in ([(1, 0)], [(0, 0), (0, 0)], [(0, -1)]):
            with self.assertRaises(ValueError):
                replay([INC], edits=edits)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_cycle(self):
        board, reads, _ = replay([CYCLE]*3, full=True)
        self.assertEqual([r.before for r in reads], [0, 2, 3])
        self.assertEqual([r.after for r in reads], [2, 3, 0])
        self.assertEqual(board.ticks, (0, 8245, 16490, 24735))
        self.assertEqual(board.hits(), [31301])
        for pin in ((639, -295), (782, -361)):
            self.assertEqual(board.hits(flip=pin), [])

    def test_two_rails(self):
        program = (CYCLE, Instruction("add", 1, 0), DEC, INC, HOLD)
        for v in range(4):
            outcomes = set()
            for mask in range(4):
                edits = [(0, d) for d in range(2) if mask >> d & 1]
                board, rows, flips = replay(program, v, edits=edits)
                self.assertEqual(len(flips), len(edits))
                if mask:
                    self.assertEqual(board.row, original)
                else:
                    original = board.row
                outcomes.add(rows[1].before)
                state = v
                for i, (u, r) in enumerate(zip(program, rows)):
                    self.assertEqual(r.before, state)
                    mid, state = expected(u, state, (i, 0) in edits, (i, 1) in edits)
                    self.assertEqual((r.middle, r.after), (mid, state))
            self.assertEqual(outcomes, set(range(4)))

    def test_repeated_write(self):
        for edits in ([], [(0, 0)], [(0, 1)], [(0, 0), (0, 1)], [(1, 0), (2, 1)]):
            board, rows, flips = replay([INC, INC, DEC, DEC], edits=edits)
            self.assertEqual(board.ticks, (0, 7880, 15760, 23640, 31520))
            state = 0
            for i, (u, r) in enumerate(zip((INC, INC, DEC, DEC), rows)):
                self.assertEqual(r.before, state)
                mid, state = expected(u, state, (i, 0) in edits, (i, 1) in edits)
                self.assertEqual((r.middle, r.after), (mid, state))
            if not flips:
                self.assertEqual(board.hits(), [board.date])


if __name__ == "__main__":
    unittest.main()
