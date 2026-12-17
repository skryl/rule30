"""Independent cone tests of read-once arithmetic, routing and bit edits."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape.three_borrow.double_tape_three_borrow import Borrow, CLOCK, LITERAL, patch, replay, tape
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve
from research.two_feedback.five.two_feedback_five import PACKETS

FAST = INVERSE_EXE.is_file() and EXE.is_file()


class PairBorrow(unittest.TestCase):
    def test_literal(self):
        self.assertEqual(LITERAL[0] ^ LITERAL[1], 1 << 18)
        for state in range(1, 5):
            b = int(state >= 3)
            for d, code in enumerate(LITERAL):
                for tail in range(128):
                    x = code + ((PACKETS[state]+(tail << 8)) << 19)
                    self.assertEqual(x >> 18 & 1, 1-d)
                    self.assertEqual(evolve(x, 3) >> 18 & 1, d ^ b)
                    self.assertEqual(evolve(x, 4) >> 16 & 1, d ^ b)
                    for edit in range(2-d):
                        y = evolve(evolve(x, 4) ^ (edit << 16), 9)
                        for _ in range(3):
                            y = evolve((y << 19)+CLOCK, 13)
                        result = 2-int(state % 2)+2*((b & (1-d)) ^ edit)
                        self.assertEqual(y & 255, PACKETS[result])

    def test_mileage(self):
        for n in (*range(200), 1024, 100001):
            p = Borrow(n, 0)
            self.assertTrue(0 <= p.pad <= 100)
            cost = 10+4*n+p.pad
            self.assertEqual(80+6*cost, 101*p.legs)
            self.assertEqual(p.period, 612+13*cost+404+1010*p.legs)
            self.assertEqual(p.period, 692+19*cost+404+909*p.legs)
        self.assertEqual(Borrow(11, 0).period, 5758)
        self.assertEqual(Borrow(12, 0).period, 13131)

    def test_raw(self):
        p = Borrow(5, 16, (False, True))
        before, = replay([p], 2, backend="python", left="01", right="11101")
        self.assertEqual((before.opened, before.written), (16, 15))
        self.assertEqual((before.tick, before.packet, before.after), (5758, 1, 2))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_routes(self):
        outcomes = set()
        for amount in (0, 13):
            p = Borrow(11, amount, route=(0, 1, 2, 0))
            for s in (1, 2):
                r, = replay([p], s, left="1", right="110")
                self.assertEqual(r.written, (amount-1) % (1 << 11))
                self.assertEqual(r.borrow, int(amount == 0))
                self.assertEqual(r.after, p.route[2*(s-1)+int(amount == 0)])
                outcomes.add(r.packet)
        self.assertEqual(outcomes, set(range(1, 5)))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_reuse_and_single_edit(self):
        program = (Borrow(11, 0), Borrow(12, 327, (True, False), (1, 1, 2, 2)))
        self.assertTrue(tape(program).endswith(tape(program[:1])))
        for s in (1, 2):
            x, y = replay(program, s)
            self.assertEqual((x.tick, y.tick), (5758, 18889))
            self.assertEqual(x.written, 2047)
            self.assertEqual(x.after, 3-s)
            for i in range(11):
                a, b = replay(program, s, edit=(0, i))
                self.assertEqual(a.written, 2**(i+1)-1)
                self.assertEqual(a.after, s)
                self.assertEqual(b.opened, y.opened)
                self.assertEqual(b.enabled, 1-y.enabled)
                self.assertEqual(abs(b.written-y.written), 1)

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_guard_and_halt(self):
        program = (Borrow(7, 0), Borrow(8, 79, (True, False), (1, 1, 0, 2)))
        for s in (1, 2):
            x = patch(program, s, 6, left="010", right="110")
            a, b = replay(program, s, guard=6, left="010", right="110")
            self.assertEqual(x.ticks, (0, a.tick, b.tick))
            self.assertEqual(b.after == 0, s == 1)
            self.assertEqual(x.hits(), [b.tick] if s == 1 else [])

    def test_bounds(self):
        for args in ((1, 2), (0, -1), (0, 0, (1,)), (0, 0, (1, 1), (1, 2, 3, 4))):
            with self.assertRaises(ValueError):
                Borrow(*args)
        with self.assertRaises(ValueError):
            patch([Borrow(4, 1)], 1, 5)
