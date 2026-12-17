"""Dual writes, live cross-limb borrows and selective stationary reporting."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.compass.overview.compass import stock
from research.double_tape.three_report.double_tape_three_report import WEST, _append, _terminal, closing, cut, guard, patch
from research.double_tape.three_tandem.double_tape_three_tandem import FINISH, LITERAL, PACKET, Tandem, limbs, replay
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve
from research.two_feedback.five.two_feedback_five import PACKETS

FAST = INVERSE_EXE.is_file() and EXE.is_file()


class DoubleWrite(unittest.TestCase):
    def test_gate(self):
        self.assertEqual(LITERAL[0] ^ LITERAL[1], 1 << 18)
        for j, s in enumerate(PACKET):
            b, c = j//2, j % 2
            packet = PACKETS[s]
            self.assertEqual((packet >> 3 & 1, packet >> 7 & 1), (b, c))
            for d, code in enumerate(LITERAL):
                for tail in range(128):
                    x = code+(packet << 19)+(tail << 27)
                    self.assertEqual(x >> 18 & 1, d)
                    f = d ^ b
                    y = evolve(x, 3)
                    self.assertEqual(y >> 18 & 7, f+4*c)
                    for change in range(1 if f else 3):
                        z = evolve(y ^ (int(change == 1) << 18), 1)
                        self.assertEqual(z >> 18 & 1, f ^ c ^ int(change == 1))
                        z = evolve(z ^ (int(change == 2) << 18), 9)
                        for k in FINISH:
                            z = evolve((z << 19)+k, 13)
                        a, u = b & (1-d), c & (1-f)
                        if change:
                            u = 0 if change == 1 else 1-u
                        self.assertEqual(z & 255, PACKETS[PACKET[2*a+u]])

    def test_duration(self):
        for n in (*range(150), 100000):
            p = Tandem(n, 0)
            self.assertTrue(0 <= p.pad <= 100)
            k = 10+5*n+p.pad
            self.assertEqual(p.period, 612+13*k+404+1010*p.legs)
            self.assertEqual(p.period, 692+19*k+404+909*p.legs)
        self.assertEqual(Tandem(8, 3).period, 5758)
        self.assertEqual(Tandem(9, 3).period, 13131)

    def test_bounds(self):
        for args in ((0, 0), (1, 2), (10, 2, 0), (10, -5)):
            with self.assertRaises(ValueError):
                limbs(*args)
        for args in ((-1, 0), (1, 3), (1, 1, (0, 1)), (1, 1, (0, 0, 0), (2, 2, 2))):
            with self.assertRaises(ValueError):
                Tandem(*args)
        with self.assertRaises(ValueError):
            patch([Tandem(9, 3)], 1)
        with self.assertRaises(ValueError):
            patch([], 0, marks=(1,))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_exact_stock(self):
        p = Tandem(5, 7)
        board = patch([p], 2)
        self.assertEqual(board.ticks, (0, 14646))
        self.assertEqual(board.terminal, 22726)
        self.assertEqual(board.row.start, cut(22726))
        self.assertEqual(board.row.left, WEST)
        self.assertEqual(board.row.right, "0")
        self.assertEqual(len(board.row.data), 22-cut(22726))
        a = _terminal(-board.row.start-board.terminal-2)
        for c in reversed(guard(6, False)+(p,)+closing(6)):
            a = _append(c, a, "auto")
        self.assertEqual(board.row.data[:-24], a)
        for j in range(board.row.start-303, board.row.start):
            self.assertEqual(board.row[j], stock(j-10*board.terminal))
        compact = patch([p], 2, full=False)
        self.assertTrue(board.row.data.endswith(compact.row.data))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_three_limb(self):
        for amount in (0, 1, 1 << 16):
            program = limbs(17, amount)
            for q in (0, 1, 2):
                h = replay(program, q, full=False)
                self.assertEqual(h.word("opened"), amount)
                self.assertEqual(h.word("middle"), (amount-(q == 2)) % 131072)
                self.assertEqual(h.word("output"), (amount-(1, 0, 2)[q]) % 131072)
                for a, b in zip(h.entries, h.entries[1:]):
                    self.assertEqual(a.borrow, b.enable)
                self.assertEqual(h.entries[-1].after == 0, q != 1 and amount == int(q == 2))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_select_and_report(self):
        program = limbs(11, 1)
        first = replay(program, 0)
        second = replay(program, 2)
        a, b = first.board.row, second.board.row
        self.assertEqual(a.start, b.start)
        self.assertEqual([a.start+i for i, (x, y) in enumerate(zip(a.data, b.data)) if x != y], [-2])
        self.assertEqual(first.hits(), [])
        self.assertEqual(second.hits(), [29292])
        self.assertEqual(second.entries[0].after, 0)
        both = replay(program, 2, marks=(1,), full=False)
        self.assertEqual(both.entries, second.entries)
        self.assertEqual(both.hits(), [14646, 29292])

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_each_write(self):
        program = limbs(11, 1)
        for i in range(11):
            for write in (1, 2):
                event = replay(program, 2, edit=(i, write))
                self.assertEqual(event.word("opened"), 1)
                self.assertEqual(event.word("middle"), (1 << i) if write == 1 else 0)
                self.assertEqual(event.word("output"), (1 << i)-1)
                self.assertEqual(event.entries[-1].after, 2)
                if i in (0, 8, 10):
                    self.assertEqual(event.hits(), [])
        with self.assertRaises(ValueError):
            replay(program, 0, edit=(0, 1))
