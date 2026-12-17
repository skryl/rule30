from unittest import TestCase

from research.compass.chime.compass_chime import Line
from research.compass.gray.compass_gray import Words, state
from research.compass.sweep.compass_sweep import path, target
from research.compass.trit.compass_trit import (code, command, compare, edge, initial, moment, pack,
                          pair, registers, replay, valid, zero_signal)


def step(n):
    return n ^ ((2 << target(n))-1)


class TestCompassTrit(TestCase):
    def test_pack(self):
        for c in range(2048):
            n = pack(c)
            self.assertTrue(valid(n))
            self.assertEqual(code(n), c)

    def test_action(self):
        for n in range(4096):
            if not valid(n):
                continue
            m = step(n)
            drop = target(n) == 0
            self.assertTrue(valid(m))
            self.assertEqual(code(m), code(n)//3 if drop else code(n)+1)
            self.assertEqual(moment(m), moment(n)+1)
            self.assertEqual((m ^ (m >> 2)).bit_count(), (n ^ (n >> 2)).bit_count()+int(drop))
            for d in range(4):
                u, v = registers(d, n), registers(d, m)
                zero = zero_signal(d, path(n))
                self.assertEqual(zero, u.y == 0)
                self.assertEqual(command(d, u, drop, zero), v)

    def test_install(self):
        for d in range(4):
            for x in range(5):
                for y in range(3**d):
                    n = initial(d, Words(x, y))
                    for i in range(y+1):
                        self.assertEqual(registers(d, n), Words(x, y-i))
                        self.assertGreater(target(n), 0)
                        n = step(n)
                    self.assertEqual(registers(d, n), Words(x+1, 3**d-1))

    def test_edge_readings(self):
        for n in (0, 1, 2, 4, 5, 9, 12, 14):
            line = Line(state(n))
            drop = edge(line)
            self.assertEqual(set(line.readings), {(3, -6, 1), (416, 400, 1)})
            self.assertEqual(drop, target(n) == 0)

    def test_pairs(self):
        for d in range(6):
            for x in range(32):
                a, b = pair(d, x)
                self.assertEqual(a ^ b, 1 << (d+5))
                self.assertEqual(registers(d+1, a), Words(3*x, 2))
                self.assertEqual(registers(d+1, b), Words(3*x+2, 2))
                self.assertEqual(path(a), path(b))
                self.assertEqual(path(a+1), (1, 2, d+5))
                self.assertEqual(path(b+1)[:3], (1, 2, d+6))
                self.assertEqual(registers(d+1, step(a+1)), Words(x, 2*3**d-1))
                self.assertEqual(registers(d+1, step(b+1)), Words(x+1, 3**(d+1)-1))

    def test_intervention(self):
        _, cmp = compare(0, 0)
        self.assertEqual(cmp.ranks, (24, 56))
        self.assertEqual(cmp.edit, (1056, 1029))
        self.assertEqual(cmp.signal, (12512, 12485))
        self.assertEqual(cmp.returns, (56768, 89536))
        _, wider = compare(1, 0)
        self.assertEqual(wider.signal, (12512, 12483))
        self.assertEqual(wider.outputs, (Words(0, 5), Words(1, 8)))

    def test_returns(self):
        _, log = replay(initial(1, Words(1, 2)), 1, 4, "0")
        self.assertEqual([r.zero for r in log], [False, False, True, False])
        self.assertEqual([r.output for r in log],
                         [Words(1, 1), Words(1, 0), Words(2, 2), Words(2, 1)])
        self.assertEqual(log[-1].next_tick, 157056)

    def test_coalescence(self):
        ref = [0]
        for _ in range(200):
            ref.append(step(ref[-1]))
        for n in range(512):
            m = n
            for i in range(3*((1 << max(1, n.bit_length()))-1)+1):
                if m in ref:
                    break
                m = step(m)
            self.assertIn(m, ref)
            if valid(n):
                self.assertEqual(m, ref[moment(n)+i])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            code(5)
        with self.assertRaises(ValueError):
            initial(1, Words(0, 3))
        with self.assertRaises(ValueError):
            replay(0, -1, 1)
        with self.assertRaises(ValueError):
            replay(0, 1, 0)
        with self.assertRaises(ValueError):
            pair(0, -1)
