"""PC-dependent physical selection of interleaved subtraction lanes."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape.three_pick.double_tape_three_pick import FINISH, LITERAL, Pick, patch, replay, tape
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve
from research.two_feedback.five.two_feedback_five import PACKETS

FAST = INVERSE_EXE.is_file() and EXE.is_file()


class InterleavedPick(unittest.TestCase):
    def test_literal_and_write(self):
        self.assertEqual(LITERAL[0] ^ LITERAL[1], 1 << 18)
        labels = ((0, 1), (2, 4))
        for state in (0, 1, 2, 4):
            packet = PACKETS[state]
            q, b = packet >> 4 & 1, packet >> 7 & 1
            self.assertEqual(state, labels[q][b])
            for d, command in enumerate(LITERAL):
                for tail in range(128):
                    x = command + ((packet+(tail << 8)) << 19)
                    self.assertEqual(x >> 18 & 1, 1-d)
                    self.assertEqual(evolve(x, 3) >> 18 & 1, d ^ (q & b))
                    self.assertEqual(evolve(x, 4) >> 16 & 1, d ^ (q & b))
                    for edit in range(2-d):
                        y = evolve(evolve(x, 4) ^ (edit << 16), 9)
                        for c in FINISH:
                            y = evolve((y << 19)+c, 13)
                        output = labels[0][1-(q & b)] if edit else labels[1-q][b & (1-(q & d))]
                        self.assertEqual(y & 255, PACKETS[output])

    def test_mileage(self):
        for n in (*range(200), 1024, 100001):
            p = Pick(n, 0, 0)
            self.assertTrue(0 <= p.pad <= 100)
            cost = 10+8*n+p.pad
            self.assertEqual(80+6*cost, 101*p.legs)
            self.assertEqual(p.period, 612+13*cost+404+1010*p.legs)
            self.assertEqual(p.period, 692+19*cost+404+909*p.legs)
        self.assertEqual(Pick(5, 0, 0).period, 5758)
        self.assertEqual(Pick(6, 0, 0).period, 13131)

    def test_raw(self):
        p = Pick(5, 16, 29, (True, False))
        for s, result in ((1, (15, 29)), (2, (16, 29))):
            r, = replay([p], s, backend="python", left="01", right="11101")
            self.assertEqual((r.opened, r.written), ((16, 29), result))
            self.assertEqual((r.tick, r.after), (5758, s))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_routes(self):
        seen = set()
        for x, y in ((0, 17), (23, 0)):
            p = Pick(5, x, y, route=(0, 1, 2, 0))
            for s in (1, 2):
                r, = replay([p], s, left="1", right="110")
                self.assertEqual(r.written, ((x-(s == 1)) % 32, (y-(s == 2)) % 32))
                self.assertEqual(r.borrow, int((x, y)[s-1] == 0))
                self.assertEqual(r.after, p.route[2*(s-1)+r.borrow])
                seen.add(r.packet)
        self.assertEqual(seen, {0, 1, 2, 4})

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_exchange_next_debit(self):
        program = (Pick(5, 0, 0), Pick(6, 37, 43))
        self.assertTrue(tape(program).endswith(tape(program[:1])))
        for s in (1, 2):
            x, y = replay(program, s)
            self.assertEqual((x.tick, y.tick), (5758, 18889))
            self.assertEqual(x.after, 3-s)
            for i in range(5):
                a, b = replay(program, s, edit=(0, i, s))
                self.assertEqual(a.written[s-1], 2**(i+1)-1)
                self.assertEqual(a.after, s)
                self.assertEqual(b.opened, y.opened)
                self.assertEqual(b.written[s-1]+1, y.written[s-1])
                self.assertEqual(b.written[2-s], y.written[2-s]+1)
                c, e = replay(program, s, edit=(0, i, 3-s))
                self.assertEqual(c.written[2-s], 32-2**(i+1))
                self.assertEqual(c.after, s)
                self.assertEqual(e, b)

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_guarded_terminal(self):
        program = (Pick(5, 0, 0), Pick(3, 6, 0, route=(1, 1, 2, 0)))
        for s in (1, 2):
            x = patch(program, s, 6, left="01", right="111")
            a, b = replay(program, s, guard=6, left="01", right="111")
            self.assertEqual(x.ticks, (0, a.tick, b.tick))
            self.assertEqual(b.after == 0, s == 1)
            self.assertEqual(x.hits(), [b.tick] if s == 1 else [])

    def test_bounds(self):
        for args in ((1, 2, 1), (0, 0, -1), (0, 0, 0, (1,)), (0, 0, 0, (0, 1), (0, 3, 1, 2))):
            with self.assertRaises(ValueError):
                Pick(*args)
        with self.assertRaises(ValueError):
            replay([Pick(3, 1, 0)], edit=(0, 0, 1))
