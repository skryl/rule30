from itertools import product
import unittest

from research.forward.wall import forward_wall as machine
from research.general.orbits.orbits import EXE
from research.general.ring_scan.ring_scan import direct
from research.general.rule30.rule30 import Row


ALL = tuple(machine.State(*p) for p in product(range(2), repeat=6))


class ForwardWall(unittest.TestCase):
    def test_all_ready(self):
        for s in ALL:
            x = machine.setup((s,))
            self.assertEqual(machine.read(x, 181), s)
            op = machine.operation(x, 181)
            p = op.after
            self.assertEqual((p.y ^ s.y, p.z ^ s.z), (1-s.address, s.address))
            self.assertEqual(p.address, 1-s.address)
            self.assertEqual(op.response ^ op.changed, 1)
            self.assertEqual(direct(x, 191, 64), x & ((1 << 191)-1))

    def test_all_phases(self):
        for w in range(512):
            x = 1 + 2*(w&1) + 4*w
            j, delay, s = machine.discover(x, 0)
            self.assertEqual(j, 1)
            self.assertLess(delay, 8)
            self.assertEqual(direct(x, 11, 64), x)
            self.assertEqual(machine.operation(direct(x, 11, delay), j).start, s)

    def test_synchronized_bank(self):
        a = ALL
        for n in range(19):
            ops = machine.bank(ALL, n)
            self.assertEqual(tuple(o.start for o in ops), a)
            a = tuple(o.after for o in ops)
        self.assertEqual(machine.setup(()), 1)

    def test_persistent_pair(self):
        for s in ALL:
            if s.hand:
                continue
            x = machine.setup((s,))
            a, b = (machine.read(direct(x, 191, t), 181) for t in (8, 16))
            self.assertEqual((b.y, b.z), (1-s.y, 1-s.z))
            self.assertEqual((b.mode, b.hand), (s.mode, 0))
            if s.mode:
                self.assertEqual((s.u ^ b.u, s.v ^ b.v), (0, int(s.y == a.z)))
            else:
                self.assertEqual((s.u ^ b.u, s.v ^ b.v), (a.y, 1-a.y))
            edited = direct(x, 191, 8) ^ (1 << (187+s.address))
            q = machine.read(direct(edited, 191, 8), 181)
            self.assertEqual(q.u ^ b.u, 1-s.mode)
            self.assertEqual(q.v ^ b.v, s.y if s.mode else 1-a.u)

    def test_command(self):
        for s in ALL:
            x = machine.setup((s,))
            a = machine.operation(x, 181)
            b = machine.operation(x ^ (1 << 186), 181)
            self.assertEqual((a.after.y ^ b.after.y, a.after.z ^ b.after.z), (1, 1))
            mid = direct(x, 191, 2) ^ (1 << 186)
            c = machine.read(direct(mid, 191, 6), 181)
            self.assertEqual((a.after.y ^ c.y, a.after.z ^ c.z), (s.mode, 1-s.mode))

    def test_single_source(self):
        base, delay, s = machine.discover(1, 0)
        self.assertEqual((base, delay, s), (1, 6, machine.State.parse("000100")))
        x = direct(1, 11, delay)
        for i in range(24):
            actual = machine.read(x, base)
            self.assertEqual(actual, s)
            self.assertEqual(s, machine.read(direct(1, 11, delay+8*i), base))
            s = s.next()
            x = direct(x, 11, 8 + (2048-64 if i % 8 == 7 else 2048))

    def test_direct_remote(self):
        d, j, phase, op = machine.remote(16)
        self.assertEqual((d, j, phase, op.start.word()), (41, 43, 5, 344))
        if EXE.is_file():
            machine.check_native(Row("1"), j, (1 << 16)+phase, op)

    def test_errors(self):
        for w in ("", "00", "00000a"):
            with self.assertRaises(ValueError):
                machine.State.parse(w)
        for x, d in ((0, 0), (1, 2)):
            with self.assertRaises(ValueError):
                machine.discover(x, d)
        with self.assertRaises(ValueError):
            machine.bank(ALL, -1)
        with self.assertRaises(ValueError):
            machine.remote(2)


if __name__ == "__main__":
    unittest.main()
