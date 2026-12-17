from itertools import product
from unittest import TestCase

from research.general.packets.relay import evolve
from research.two_ray.overview.two_ray import State
from research.two_six.overview.two_six import initial, step
from research.two_six.chain.two_six_chain import bus, cycle
from research.two_six.final.two_six_final import LOOP, closing, install


class FinalInstruction(TestCase):
    def test_closing(self):
        for yes, no, bit in product(range(2), repeat=3):
            x = closing(yes, no)
            self.assertEqual((x >> 3 & 1, x >> 8 & 1), (yes, no))
            self.assertEqual(evolve(x | ((bit+2) << 14), 7) & 3, 2+(yes if bit else no))

    def test_silent_loop_and_all_edits(self):
        a = install(LOOP, (0, (1,)))
        self.assertEqual((a.handoff(0), a.handoff(a.size)), ((1, 1815), (81, 1735)))
        normal = a.replay(extra=1000)
        self.assertEqual((normal.exits, normal.signal, normal.hits), ((0, 1), 0, ()))
        self.assertEqual(a.result(normal), (False, 0, (1, 0)))
        pairs = tuple(bus(LOOP, (0, (1,))))
        for k in range(a.size+1):
            r = a.replay(k, extra=101)
            self.assertEqual(r.bits, tuple(p[int(i < k)] for i, p in enumerate(pairs)))
            self.assertEqual(r.commands, (0,)*(k+1)+(1,)*(a.size-k))
            self.assertEqual((r.signal, r.hits[0]), (1, 1608))
            if k == a.size:
                self.assertEqual(r.bits, normal.bits)
                self.assertEqual(a.replay(k, extra=101, backend="auto"), r)

    def test_machine(self):
        program = (("decX", 1, 4), ("decY", 4, 0), ("incX", 1), ("incY", 4), ("halt",))
        for pc in range(len(program)):
            for x, y in ((0, 0), (2, 1)):
                s = State(pc, x, y)
                record = initial(program, s)
                a = install(program, record)
                t = a.replay(extra=202)
                target, digits = step(program, record)
                done = target == 4
                self.assertEqual(a.result(t), (done, target, digits))
                self.assertEqual(t.signal, done)
                self.assertEqual(t.hits[:1], (a.deadline,) if done else ())
                u = s.step(program)
                self.assertEqual((target, sum(d*6**i for i, d in enumerate(digits))),
                                 (u.pc, 2**u.x*3**u.y))
                alt = a.replay(0)
                self.assertEqual(a.result(alt), cycle(program, record, flip=True))
                self.assertEqual(alt.hits[:1], (a.deadline,) if a.result(alt).halt else ())

    def test_ports(self):
        a = install(LOOP, (0, (2,)))
        b = a.set(0, 0)
        self.assertEqual((a.row.start, a.row.left), (b.row.start, b.row.left))
        self.assertEqual([a.row.start+i for i, (u, v) in enumerate(
            zip(a.row.data, b.row.data, strict=True)) if u != v], [a.start+2])
        self.assertEqual(b.replay().hits[0], b.deadline)
        self.assertFalse(a.replay().hits)
        self.assertEqual(a.replay(0).bits, b.replay().bits)
        with self.assertRaises(ValueError):
            a.set(1, 1)
        with self.assertRaises(ValueError):
            a.replay(-1)
        with self.assertRaises(ValueError):
            a.replay(a.size+1)
        with self.assertRaises(ValueError):
            a.replay(extra=-1)
